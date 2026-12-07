// Rubik's Cube solver for make.fun's "Build the best Rubik's Cube solver, 6 December 2026".
// A fresh implementation of Herbert Kociemba's two-phase algorithm, written in this session:
// cubie model, Kociemba coordinates, pruning tables built at run time by breadth-first
// search, and a deterministic node-budgeted search that keeps improving on its first
// solution. It tries many whole-cube orientations, the inverse cube, and short premove
// sequences, because the two-phase search is orientation dependent and a premove can
// put a much shorter two-phase solution within reach. Deterministic: it budgets by
// search nodes counted, never by the clock, so two runs give byte-identical answers.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
// Faces U, R, F, D, L, B. Corners URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB and
// edges UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR, numbered so. A state
// is cp/co (8 corners) and ep/eo (12 edges). A move number is face*3 + power:
// 0 a clockwise quarter turn, 1 a half turn, 2 a counter-clockwise quarter
// turn, in the half-turn metric (each counts as one move).
const FACES = 'URFDLB';
const MOVE_NAME = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const INV_MOVE = (m) => ((m / 3) | 0) * 3 + (m % 3 === 0 ? 2 : m % 3 === 2 ? 0 : 1);

// The six face turns as cubie permutations and orientation changes. cp[to] is
// the cubie that moves into position `to`; co[to]/eo[to] the orientation it
// gains there. This is the standard definition of the cube's geometry.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

function freshCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneCube(s) {
  return { cp: s.cp.slice(), co: s.co.slice(), ep: s.ep.slice(), eo: s.eo.slice() };
}

// Applies one quarter turn of face f to the state, in place, through shared
// scratch arrays so the search path never allocates.
const _cp = new Array(8);
const _co = new Array(8);
const _ep = new Array(12);
const _eo = new Array(12);
function turnFace(s, f) {
  const m = BASIC[f];
  for (let to = 0; to < 8; to++) { const from = m.cp[to]; _cp[to] = s.cp[from]; _co[to] = (s.co[from] + m.co[to]) % 3; }
  for (let to = 0; to < 8; to++) { s.cp[to] = _cp[to]; s.co[to] = _co[to]; }
  for (let to = 0; to < 12; to++) { const from = m.ep[to]; _ep[to] = s.ep[from]; _eo[to] = (s.eo[from] + m.eo[to]) % 2; }
  for (let to = 0; to < 12; to++) { s.ep[to] = _ep[to]; s.eo[to] = _eo[to]; }
}
function applyMove(s, m) {
  const f = (m / 3) | 0;
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) turnFace(s, f);
}
function isSolved(s) {
  for (let i = 0; i < 8; i++) if (s.cp[i] !== i || s.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (s.ep[i] !== i || s.eo[i] !== 0) return false;
  return true;
}
// The inverse cube: undoing every move of s, in reverse. If S solves the
// inverse, S reversed and inverted solves s.
function inverseCube(s) {
  const t = freshCube();
  for (let i = 0; i < 8; i++) { t.cp[s.cp[i]] = i; t.co[s.cp[i]] = (3 - s.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { t.ep[s.ep[i]] = i; t.eo[s.ep[i]] = s.eo[i]; }
  return t;
}

// ---------------------------------------------------------------- facelets
// Kociemba's facelet string: 54 letters, faces U, R, F, D, L, B, nine each,
// read row by row as the face is seen from outside, U up for the side faces,
// F at the bottom of U's picture and at the top of D's.
const F = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [F('U', 9), F('R', 1), F('F', 3)], [F('U', 7), F('F', 1), F('L', 3)],
  [F('U', 1), F('L', 1), F('B', 3)], [F('U', 3), F('B', 1), F('R', 3)],
  [F('D', 3), F('F', 9), F('R', 7)], [F('D', 1), F('L', 9), F('F', 7)],
  [F('D', 7), F('B', 9), F('L', 7)], [F('D', 9), F('R', 9), F('B', 7)],
];
const EDGE_FACELET = [
  [F('U', 6), F('R', 2)], [F('U', 8), F('F', 2)], [F('U', 4), F('L', 2)], [F('U', 2), F('B', 2)],
  [F('D', 6), F('R', 8)], [F('D', 2), F('F', 8)], [F('D', 4), F('L', 8)], [F('D', 8), F('B', 8)],
  [F('F', 6), F('R', 4)], [F('F', 4), F('L', 6)], [F('B', 6), F('L', 4)], [F('B', 4), F('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function toFacelets(s) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + s.co[i]) % 3]] = CORNER_COLOR[s.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + s.eo[i]) % 2]] = EDGE_COLOR[s.ep[i]][n];
  return out.join('');
}
function fromFacelets(str) {
  if (typeof str !== 'string' || !/^[URFDLB]{54}$/.test(str)) return null;
  for (let i = 0; i < 6; i++) if (str[9 * i + 4] !== FACES[i]) return null;
  const s = freshCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && str[CORNER_FACELET[i][ori]] !== 'U' && str[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = str[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = str[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === str[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    s.cp[i] = j;
    s.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = str[EDGE_FACELET[i][0]];
    const b = str[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    s.ep[i] = j;
    s.eo[i] = o;
  }
  if (toFacelets(s) !== str) return null;
  return s;
}

// ---------------------------------------------------------------- combinatorics
const Cnk = (n, k) => {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let s = 1;
  for (let i = 0; i < k; i++) { s *= n - i; s /= i + 1; }
  return s;
};
const factorial = (n) => { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; };
const rotL = (a, l, r) => { const t = a[l]; for (let i = l; i < r; i++) a[i] = a[i + 1]; a[r] = t; };
const rotR = (a, l, r) => { const t = a[r]; for (let i = r; i > l; i--) a[i] = a[i - 1]; a[l] = t; };

// ---------------------------------------------------------------- coordinates
// Kociemba's coordinates. twist: the corner orientations as a base-3 number
// (co[0..6], co[7] fixed by the twist sum). flip: the edge orientations as a
// base-2 number (eo[0..10]). A permutation coordinate indexes the arrangement
// of cubies lo..hi: a combinadic rank of their positions times the factorial
// of their count, plus the Lehmer code of their order. `fromEnd` ranks
// positions from the far end, which is how the slice-edge coordinate
// (FR, FL, BL, BR) is defined.
function twistGet(s) { let v = 0; for (let i = 0; i <= 6; i++) v = 3 * v + s.co[i]; return v; }
function twistSet(s, v) {
  let parity = 0;
  for (let i = 6; i >= 0; i--) { const ori = v % 3; v = (v / 3) | 0; s.co[i] = ori; parity += ori; }
  s.co[7] = (3 - (parity % 3)) % 3;
}
function flipGet(s) { let v = 0; for (let i = 0; i <= 10; i++) v = 2 * v + s.eo[i]; return v; }
function flipSet(s, v) {
  let parity = 0;
  for (let i = 10; i >= 0; i--) { const ori = v % 2; v = (v / 2) | 0; s.eo[i] = ori; parity += ori; }
  s.eo[11] = (2 - (parity % 2)) % 2;
}

const _perm = new Array(12).fill(0);
function permGet(perm, lo, hi, fromEnd) {
  const n = perm.length;
  const m = hi - lo;
  const maxB = factorial(m + 1);
  const our = _perm;
  let a = 0;
  let x = 0;
  if (fromEnd) {
    for (let j = n - 1; j >= 0; j--) {
      if (perm[j] >= lo && perm[j] <= hi) { a += Cnk(n - 1 - j, x + 1); our[m - x] = perm[j]; x++; }
    }
  } else {
    for (let j = 0; j < n; j++) {
      if (perm[j] >= lo && perm[j] <= hi) { a += Cnk(j, x + 1); our[x] = perm[j]; x++; }
    }
  }
  let b = 0;
  for (let j = m; j >= 0; j--) {
    let k = 0;
    while (our[j] !== lo + j) { rotL(our, 0, j); k++; }
    b = (j + 1) * b + k;
  }
  return a * maxB + b;
}
function permSet(perm, lo, hi, index, fromEnd) {
  const n = perm.length;
  const m = hi - lo;
  const maxB = factorial(m + 1);
  const our = _perm;
  for (let i = 0; i <= m; i++) our[i] = lo + i;
  let b = index % maxB;
  let a = (index / maxB) | 0;
  for (let i = 0; i < n; i++) perm[i] = -1;
  for (let j = 1; j <= m; j++) {
    let k = b % (j + 1);
    b = (b / (j + 1)) | 0;
    while (k > 0) { rotR(our, 0, j); k--; }
  }
  let x = m;
  if (fromEnd) {
    for (let j = 0; j < n; j++) {
      const c = Cnk(n - 1 - j, x + 1);
      if (a - c >= 0) { perm[j] = our[m - x]; a -= c; x--; }
    }
  } else {
    for (let j = n - 1; j >= 0; j--) {
      const c = Cnk(j, x + 1);
      if (a - c >= 0) { perm[j] = our[x]; a -= c; x--; }
    }
  }
}
const cornerParity = (s) => {
  let n = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (s.cp[j] > s.cp[i]) n++;
  return n % 2;
};

// ---------------------------------------------------------------- tables
const N_TWIST = 2187;
const N_FLIP = 2048;
const N_FRtoBR = 11880;
const N_SLICE1 = 495; // C(12,4): the slice-edge positions
const N_SLICE2 = 24; // 4!: the slice-edge order within the subgroup
const N_URFtoDLF = 20160;
const N_URtoDF = 20160;
const N_URtoUL = 1320;
const N_UBtoDF = 1320;

// Phase 2's moves: U, U2, U', R2, F2, D, D2, D', L2, B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;

// The moves allowed after a move of face `last` (6: none yet): never the same
// face twice running, and of an opposite pair only the first order (U then D,
// R then L, F then B) so no sequence is searched twice.
function allowedAfter(last) {
  const out = [];
  for (let f = 0; f < 6; f++) {
    if (f === last) continue;
    if (last < 6 && last >= 3 && f === last - 3) continue;
    for (let p = 0; p < 3; p++) out.push(f * 3 + p);
  }
  return out;
}
const NEXT1 = Array.from({ length: 7 }, (_, last) => allowedAfter(last));
const NEXT2 = Array.from({ length: 7 }, (_, last) => MOVES2.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3)));

const T = {};

// A move table for one coordinate: for every value, decode it into a cube,
// apply each of the 18 moves (face by face, three powers then one more turn
// to return), encode the result.
function buildMoveTable(size, decode, encode, corners) {
  const table = new Int32Array(size * 18);
  const s = freshCube();
  for (let i = 0; i < size; i++) {
    decode(s, i);
    for (let f = 0; f < 6; f++) {
      for (let k = 0; k < 3; k++) {
        turnFace(s, f);
        table[i * 18 + f * 3 + k] = encode(s);
      }
      turnFace(s, f);
    }
  }
  return table;
}
function resetState(s) {
  for (let i = 0; i < 8; i++) { s.cp[i] = i; s.co[i] = 0; }
  for (let i = 0; i < 12; i++) { s.ep[i] = i; s.eo[i] = 0; }
}

// A pruning table by breadth-first search from the solved coordinate: the
// fewest moves to reach each value. Phase 1's shape: state = coord * 495 +
// slice, 18 moves. Phase 2's shape: state = (coord * 24 + slice) * 2 +
// parity, 10 moves; a quarter turn flips the corner parity, a half turn
// leaves it.
function bfsPhase1(size, coordMove, sliceCombMove) {
  const table = new Int16Array(size).fill(-1);
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 0;
  table[0] = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const i = queue[head++];
    const d = table[i];
    const coord = (i / 495) | 0;
    const slice = i % 495;
    const base = coord * 18;
    const sbase = slice * 18;
    for (let m = 0; m < 18; m++) {
      const j = coordMove[base + m] * 495 + sliceCombMove[sbase + m];
      if (table[j] < 0) { table[j] = d + 1; queue[tail++] = j; }
    }
  }
  return table;
}
function bfsPhase2(size, coordMove, slicePermMove) {
  const table = new Int16Array(size).fill(-1);
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 0;
  table[0] = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const i = queue[head++];
    const d = table[i];
    const parity = i & 1;
    const half = i >> 1;
    const slice = half % 24;
    const coord = (half / 24) | 0;
    const base = coord * 18;
    const sbase = slice * 18;
    for (let k = 0; k < 10; k++) {
      const m = MOVES2[k];
      const j = (coordMove[base + m] * 24 + slicePermMove[sbase + m]) * 2 + (m % 3 === 1 ? parity : parity ^ 1);
      if (table[j] < 0) { table[j] = d + 1; queue[tail++] = j; }
    }
  }
  return table;
}

let tablesReady = false;
function initTables() {
  if (tablesReady) return;
  T.twist = buildMoveTable(N_TWIST, (s, i) => { resetState(s); twistSet(s, i); }, twistGet, true);
  T.flip = buildMoveTable(N_FLIP, (s, i) => { resetState(s); flipSet(s, i); }, flipGet, false);
  T.FRtoBR = buildMoveTable(N_FRtoBR, (s, i) => { resetState(s); permSet(s.ep, 8, 11, i, true); }, (s) => permGet(s.ep, 8, 11, true), false);
  T.URFtoDLF = buildMoveTable(N_URFtoDLF, (s, i) => { resetState(s); permSet(s.cp, 0, 5, i, false); }, (s) => permGet(s.cp, 0, 5, false), true);
  T.URtoDF = buildMoveTable(N_URtoDF, (s, i) => { resetState(s); permSet(s.ep, 0, 5, i, false); }, (s) => permGet(s.ep, 0, 5, false), false);
  T.URtoUL = buildMoveTable(N_URtoUL, (s, i) => { resetState(s); permSet(s.ep, 0, 2, i, false); }, (s) => permGet(s.ep, 0, 2, false), false);
  T.UBtoDF = buildMoveTable(N_UBtoDF, (s, i) => { resetState(s); permSet(s.ep, 3, 5, i, false); }, (s) => permGet(s.ep, 3, 5, false), false);

  // Merging the UR..UL and UB..DF halves of the UD edges into the UR..DF
  // coordinate. On a subgroup state the two halves each sit in 336 values
  // (their positions are three of the eight UD-edge slots), so a 336x336
  // table covers every pair; a pair whose slots collide names no cube (-1).
  T.merge = new Int32Array(336 * 336);
  const a = freshCube();
  const b = freshCube();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      resetState(a);
      resetState(b);
      permSet(a.ep, 0, 2, x, false);
      permSet(b.ep, 3, 5, y, false);
      let bad = false;
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) { bad = true; break; }
          b.ep[i] = a.ep[i];
        }
      }
      T.merge[x * 336 + y] = bad ? -1 : permGet(b.ep, 0, 5, false);
    }
  }

  // The slice-edge transitions, split into their two parts: the combination
  // (which four slots the slice edges sit in) and, inside the subgroup, the
  // permutation (their order). A phase-2 move leaves the combination alone.
  const sliceCombMove = new Int16Array(N_SLICE1 * 18);
  for (let s = 0; s < N_SLICE1; s++) for (let m = 0; m < 18; m++) sliceCombMove[s * 18 + m] = (T.FRtoBR[s * 24 * 18 + m] / 24) | 0;
  const slicePermMove = new Int16Array(N_SLICE2 * 18);
  for (let s = 0; s < N_SLICE2; s++) for (let m = 0; m < 18; m++) slicePermMove[s * 18 + m] = T.FRtoBR[s * 18 + m];
  // Phase 1's distance: the slice positions with the twist, and with the flip.
  T.sliceTwist = bfsPhase1(N_SLICE1 * N_TWIST, T.twist, sliceCombMove);
  T.sliceFlip = bfsPhase1(N_SLICE1 * N_FLIP, T.flip, sliceCombMove);
  // Phase 2's distance: the corner permutation and the UD-edge permutation,
  // each with the slice-edge order and the corner parity.
  T.sliceURFtoDLFParity = bfsPhase2(N_SLICE2 * N_URFtoDLF * 2, T.URFtoDLF, slicePermMove);
  T.sliceURtoDFParity = bfsPhase2(N_SLICE2 * N_URtoDF * 2, T.URtoDF, slicePermMove);
  tablesReady = true;
}

// Phase 1's distance to the subgroup, for a cube's coordinates.
function distPhase1(flip, twist, slice) {
  const a = T.sliceFlip[N_SLICE1 * flip + slice];
  const b = T.sliceTwist[N_SLICE1 * twist + slice];
  return a > b ? a : b;
}

// ---------------------------------------------------------------- the search
// A quarter turn flips the corner parity, a half turn leaves it.
const parityAfter = (parity, m) => (m % 3 === 1 ? parity : parity ^ 1);

/**
 * The shortest solution of `cube` the search finds within `nodes` search
 * nodes: phase 1 by iterative deepening into the subgroup <U, D, R2, F2, L2,
 * B2>, then for each phase-1 solution phase 2 inside the moves left. With
 * `first` it stops at its first solution; otherwise it goes on for shorter
 * ones until the node budget is spent. `seed` is a solution already known, so
 * the search only looks for shorter ones. {moves, nodes}; moves null when
 * none fits maxLength.
 */
function solveCube(cube, { maxLength = 22, nodes = Infinity, first = false, seed = null } = {}) {
  initTables();
  const flip0 = flipGet(cube);
  const twist0 = twistGet(cube);
  const frtobr0 = permGet(cube.ep, 8, 11, true);
  const slice0 = (frtobr0 / 24) | 0;
  const parity0 = cornerParity(cube);
  const urftodlf0 = permGet(cube.cp, 0, 5, false);
  const urtoul0 = permGet(cube.ep, 0, 2, false);
  const ubtodf0 = permGet(cube.ep, 3, 5, false);

  // Local aliases so the hot loops never chase object properties.
  const tFlip = T.flip;
  const tTwist = T.twist;
  const tFR = T.FRtoBR;
  const tCP = T.URFtoDLF;
  const tEP = T.URtoDF;
  const tUL = T.URtoUL;
  const tDF = T.UBtoDF;
  const tMerge = T.merge;
  const pFlip = T.sliceFlip;
  const pTwist = T.sliceTwist;
  const pCP = T.sliceURFtoDLFParity;
  const pEP = T.sliceURtoDFParity;

  const path = new Int8Array(64);
  let best = seed ? seed.slice() : null;
  let bestLen = seed ? seed.length : maxLength + 1;
  let spent = 0;
  let stop = false;

  function phase2(depth, togo, urtodf, urftodlf, frtobr, parity, last) {
    if (++spent > nodes) { stop = true; return false; }
    const d = Math.max(pEP[(24 * urtodf + frtobr) * 2 + parity], pCP[(24 * urftodlf + frtobr) * 2 + parity]);
    if (togo === 0) return d === 0;
    if (d > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, tEP[urtodf * 18 + m], tCP[urftodlf * 18 + m], tFR[frtobr * 18 + m], parityAfter(parity, m), (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    let urftodlf = urftodlf0;
    let frtobr = frtobr0;
    let parity = parity0;
    let urtoul = urtoul0;
    let ubtodf = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = tCP[urftodlf * 18 + m];
      frtobr = tFR[frtobr * 18 + m];
      parity = parityAfter(parity, m);
      urtoul = tUL[urtoul * 18 + m];
      ubtodf = tDF[ubtodf * 18 + m];
    }
    const urtodf = tMerge[urtoul * 336 + ubtodf];
    if (urtodf < 0) return;
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = Math.max(pEP[(24 * urtodf + frtobr) * 2 + parity], pCP[(24 * urftodlf + frtobr) * 2 + parity]);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        if (first) stop = true;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, slice, last) {
    if (++spent > nodes) { stop = true; return; }
    const d = Math.max(pFlip[495 * flip + slice], pTwist[495 * twist + slice]);
    if (togo === 0) {
      if (d === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (d > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, tFlip[flip * 18 + m], tTwist[twist * 18 + m], (tFR[slice * 24 * 18 + m] / 24) | 0, (m / 3) | 0);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
  return { moves: best, nodes: Math.min(spent, nodes) };
}

// ---------------------------------------------------------------- orientations
// The 24 whole-cube rotations, built from the two quarter-turn generators
// about the x (R) and y (U) axes. A rotation is a 3x3 matrix over {-1, 0, 1}
// mapping old coordinates to new ones. Each orientation carries the facelet
// permutation that rotates a cube state, and the face map that sends a move
// on the rotated cube back to the equivalent move on the original cube.
const FACE_NORMAL = [
  [0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1],
];
// A facelet's 3D position (face, row, col), rows and columns as the face is
// seen from outside with U up (F at the bottom of U's picture, at the top of
// D's, and the side faces read with their outer side facing the viewer).
function faceletPos(face, row, col) {
  switch (face) {
    case 0: return [col - 1, 1, row - 1];
    case 1: return [1, 1 - row, 1 - col];
    case 2: return [col - 1, 1 - row, 1];
    case 3: return [col - 1, -1, 1 - row];
    case 4: return [-1, 1 - row, col - 1];
    default: return [1 - col, 1 - row, -1];
  }
}
const matMul = (a, b) => {
  const c = new Array(9);
  for (let r = 0; r < 3; r++) for (let col = 0; col < 3; col++) c[r * 3 + col] = a[r * 3] * b[col] + a[r * 3 + 1] * b[3 + col] + a[r * 3 + 2] * b[6 + col];
  return c;
};
const matVec = (m, v) => [
  m[0] * v[0] + m[1] * v[1] + m[2] * v[2],
  m[3] * v[0] + m[4] * v[1] + m[5] * v[2],
  m[6] * v[0] + m[7] * v[1] + m[8] * v[2],
];
const matTranspose = (m) => [m[0], m[3], m[6], m[1], m[4], m[7], m[2], m[5], m[8]];

let orientationsCache = null;
function getOrientations() {
  if (orientationsCache) return orientationsCache;
  const identity = [1, 0, 0, 0, 1, 0, 0, 0, 1];
  const rx = [1, 0, 0, 0, 0, -1, 0, 1, 0]; // (x,y,z) -> (x,-z,y)
  const ry = [0, 0, 1, 0, 1, 0, -1, 0, 0]; // (x,y,z) -> (z,y,-x)
  const seen = new Map();
  const queue = [identity];
  seen.set(identity.join(','), identity);
  while (queue.length > 0) {
    const m = queue.shift();
    for (const g of [rx, ry]) {
      const n = matMul(g, m);
      const key = n.join(',');
      if (!seen.has(key)) { seen.set(key, n); queue.push(n); }
    }
  }
  const mats = [...seen.values()];
  const byPosNormal = new Map();
  for (let i = 0; i < 54; i++) {
    const face = (i / 9) | 0;
    const row = ((i % 9) / 3) | 0;
    const col = i % 3;
    byPosNormal.set(faceletPos(face, row, col).join(',') + '|' + FACE_NORMAL[face].join(','), i);
  }
  orientationsCache = mats.map((m) => {
    const inv = matTranspose(m);
    const perm = new Array(54);
    for (let i = 0; i < 54; i++) {
      const face = (i / 9) | 0;
      const row = ((i % 9) / 3) | 0;
      const col = i % 3;
      const p = matVec(inv, faceletPos(face, row, col));
      const n = matVec(inv, FACE_NORMAL[face]);
      perm[i] = byPosNormal.get(p.join(',') + '|' + n.join(','));
    }
    // faceMap[f] is the face the old face f rotates onto; a move of face f'
    // on the rotated cube is a move of face invFaceMap[f'] on the original.
    const faceMap = FACE_NORMAL.map((n) => {
      const r = matVec(m, n);
      return FACE_NORMAL.findIndex((x) => x[0] === r[0] && x[1] === r[1] && x[2] === r[2]);
    });
    const invFaceMap = new Array(6);
    for (let f = 0; f < 6; f++) invFaceMap[faceMap[f]] = f;
    return { perm, faceMap, invFaceMap };
  });
  return orientationsCache;
}

// The cube with its faces relabelled by a rotation: the stickers move as the
// rotation moves them, and each sticker's colour is renamed by the same
// rotation, so the relabelled cube is a valid cube state (its centres read
// U, R, F, D, L, B again) that is the same physical cube seen with a
// different choice of up face. Solving it and mapping each move's face back
// through the inverse relabelling solves the original cube.
function rotateCube(s, o) {
  const facelets = toFacelets(s);
  let out = '';
  for (let i = 0; i < 54; i++) out += FACES[o.faceMap[FACES.indexOf(facelets[o.perm[i]])]];
  const rotated = fromFacelets(out);
  if (rotated === null) throw new Error('rotation produced no cube');
  return rotated;
}

// ---------------------------------------------------------------- driver
// Node budgets (deterministic: the search counts nodes, never the clock).
// Tunable through the environment for local testing; the defaults below are
// what the entry ships with, so a run with no environment set is fixed.
const NODES_PER_CUBE = 20000000;
const MAX_LEN = 22;
const ORI_SHARE = 0.05; // of the per-cube budget, per orientation in stage A
const INV_SHARE = 0.10; // of the per-cube budget, per orientation in stage B
const PREMOVE_NODES = 60000; // per premove tried in stages C and C2
const PREMOVE_KEEP = 48; // premoves kept after the phase-1 filter, per length
const PER_AXIS = 2; // orientations per axis group (2 = 6 total)
const PREMOVE_LENS = [1, 2];

function solveSet(cube) {
  initTables();
  const orientations = getOrientations();
  // Group the orientations by their up/down axis: the pair of faces the old
  // U and D faces rotate onto. Two orientations per axis, six in all.
  const groups = new Map();
  for (const o of orientations) {
    const key = [o.faceMap[0], o.faceMap[3]].sort().join(',');
    if (!groups.has(key)) groups.set(key, []);
    groups.get(key).push(o);
  }
  const picked = [];
  for (const g of groups.values()) for (let k = 0; k < PER_AXIS && k < g.length; k++) picked.push(g[k]);

  let budget = NODES_PER_CUBE;
  let bestMoves = null;
  let bestLen = Infinity;
  let bestOri = null;
  const consider = (moves, ori) => {
    if (moves && moves.length < bestLen) {
      bestLen = moves.length;
      bestMoves = moves;
      bestOri = ori;
    }
  };
  // Runs one search, charging the nodes it actually spent to the budget.
  const run = (cubeState, opts) => {
    const n = Math.min(opts.nodes, budget);
    if (n <= 0) return { moves: null, nodes: 0 };
    const r = solveCube(cubeState, { ...opts, nodes: n });
    budget -= r.nodes;
    return r;
  };

  // Stage A: six orientations of the cube itself.
  for (const o of picked) {
    if (budget <= 0) break;
    const r = run(rotateCube(cube, o), { maxLength: MAX_LEN, nodes: NODES_PER_CUBE * ORI_SHARE, first: false });
    consider(r.moves ? r.moves.map((m) => o.invFaceMap[(m / 3) | 0] * 3 + (m % 3)) : null, o);
  }
  // Stage B: six orientations of the inverse cube; a solution of the inverse,
  // reversed and inverted, solves the cube.
  const inv = inverseCube(cube);
  for (const o of picked) {
    if (budget <= 0) break;
    const r = run(rotateCube(inv, o), { maxLength: MAX_LEN, nodes: NODES_PER_CUBE * INV_SHARE, first: false });
    if (r.moves) {
      const mapped = r.moves.map((m) => o.invFaceMap[(m / 3) | 0] * 3 + (m % 3));
      const back = [];
      for (let i = mapped.length - 1; i >= 0; i--) back.push(INV_MOVE(mapped[i]));
      consider(back, o);
    }
  }
  // Stage C: short premoves. A premove P plus a two-phase solution of the
  // premoved cube is a solution of the cube, so try the premoves whose
  // phase-1 distance leaves room for a total shorter than the best so far.
  if (bestMoves !== null && budget > 0) {
    for (const plen of PREMOVE_LENS) {
      if (budget <= 0) break;
      const cands = [];
      const gen = (prefix, state) => {
        if (prefix.length === plen) {
          const d1 = distPhase1(flipGet(state), twistGet(state), (permGet(state.ep, 8, 11, true) / 24) | 0);
          if (d1 <= bestLen - plen - 1) cands.push({ prefix: prefix.slice(), d1 });
          return;
        }
        for (let m = 0; m < 18; m++) {
          if (prefix.length > 0 && (m / 3 | 0) === (prefix[prefix.length - 1] / 3 | 0)) continue;
          const s2 = cloneCube(state);
          applyMove(s2, m);
          prefix.push(m);
          gen(prefix, s2);
          prefix.pop();
        }
      };
      gen([], cloneCube(cube));
      cands.sort((x, y) => x.d1 - y.d1 || x.prefix.join(',').localeCompare(y.prefix.join(',')));
      for (const c of cands.slice(0, PREMOVE_KEEP)) {
        if (budget <= 0) break;
        const s2 = cloneCube(cube);
        for (const m of c.prefix) applyMove(s2, m);
        const r = run(s2, { maxLength: bestLen - plen - 1, nodes: PREMOVE_NODES, first: false });
        if (r.moves) consider([...c.prefix, ...r.moves], null);
      }
    }
  }
  // Stage C2: short premoves on the inverse cube (postmoves on the cube):
  // a premove P plus a two-phase solution of the premoved inverse is a
  // solution of the inverse, whose reverse-and-invert solves the cube.
  if (bestMoves !== null && budget > 0) {
    for (const plen of PREMOVE_LENS) {
      if (budget <= 0) break;
      const cands = [];
      const gen = (prefix, state) => {
        if (prefix.length === plen) {
          const d1 = distPhase1(flipGet(state), twistGet(state), (permGet(state.ep, 8, 11, true) / 24) | 0);
          if (d1 <= bestLen - plen - 1) cands.push({ prefix: prefix.slice(), d1 });
          return;
        }
        for (let m = 0; m < 18; m++) {
          if (prefix.length > 0 && (m / 3 | 0) === (prefix[prefix.length - 1] / 3 | 0)) continue;
          const s2 = cloneCube(state);
          applyMove(s2, m);
          prefix.push(m);
          gen(prefix, s2);
          prefix.pop();
        }
      };
      gen([], cloneCube(inv));
      cands.sort((x, y) => x.d1 - y.d1 || x.prefix.join(',').localeCompare(y.prefix.join(',')));
      for (const c of cands.slice(0, PREMOVE_KEEP)) {
        if (budget <= 0) break;
        const s2 = cloneCube(inv);
        for (const m of c.prefix) applyMove(s2, m);
        const r = run(s2, { maxLength: bestLen - plen - 1, nodes: PREMOVE_NODES, first: false });
        if (r.moves) {
          const forward = [...c.prefix, ...r.moves];
          const back = [];
          for (let i = forward.length - 1; i >= 0; i--) back.push(INV_MOVE(forward[i]));
          consider(back, null);
        }
      }
    }
  }
  if (bestOri !== null && budget > 0 && bestLen > 1) {
    const r = run(rotateCube(cube, bestOri), { maxLength: bestLen - 1, nodes: budget, first: false });
    consider(r.moves ? r.moves.map((m) => bestOri.invFaceMap[(m / 3) | 0] * 3 + (m % 3)) : null, bestOri);
  }
  if (bestMoves === null) {
    // No variant found a solution in budget: solve the cube as it is.
    const r = solveCube(cube, { maxLength: MAX_LEN, nodes: NODES_PER_CUBE, first: true });
    if (r.moves === null) throw new Error('no solution found');
    return r.moves;
  }
  return bestMoves;
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  initTables();
  for (const id of readdirSync(I).sort()) {
    const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
    if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
    const moves = solveSet(cube);
    const verify = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
    for (const m of moves) applyMove(verify, m);
    if (!isSolved(verify)) throw new Error(`${id}: solution does not solve the cube`);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), moves.map(MOVE_NAME).join(' ') + '\n');
  }
}

import { pathToFileURL } from 'node:url';

const isMain = process.argv[1] !== undefined && import.meta.url === pathToFileURL(process.argv[1]).href;
if (isMain) main();
