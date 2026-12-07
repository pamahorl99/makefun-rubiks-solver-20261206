# Rubik's Cube Solver — make.fun bounty entry

Entry for make.fun's **"Build the best Rubik's Cube solver, 6 December 2026"**
(`rubiks-cube-solver-01-run-20261206`), $150 in USDC.

## What it does

`main.ts` solves a set of 10 scrambled 3x3x3 cubes in one run. Each instance is a
`cube.txt` facelet string under `/input/<id>/`; the program writes its answer as
`/output/<id>/solution.txt` (moves separated by spaces, half-turn metric).

## How it works

A fresh implementation of Herbert Kociemba's two-phase algorithm, written for this
entry:

- Cubie model with Kociemba coordinates (corner twist, edge flip, slice edges,
  corner/edge permutations) and pruning tables built at run time by
  breadth-first search.
- Deterministic node-budgeted depth-first search that keeps improving on its
  first solution (phase 1 into the subgroup `<U, D, R2, F2, L2, B2>`, then
  phase 2 inside it).
- It tries six whole-cube orientations of the cube and of its inverse (a
  solution of the inverse, reversed and inverted, solves the cube), then short
  premove sequences filtered by their phase-1 distance, and finally deepens
  the best orientation found — all under one node budget per cube, counted
  deterministically, never by the clock, so two runs give byte-identical
  answers.

## Run it

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Node 22+ (type stripping). No dependencies, no network, no clock reads.

## Practice score

705,768 of 1,000,000 on the kit's practice set (10/10 answered), in ~10 s on
this machine — well inside the 60 s wall budget.

## License

MIT. See `LICENSE`.
