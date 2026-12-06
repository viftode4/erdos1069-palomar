# Erdős Problem 1069 and the Szemerédi–Trotter theorem in Lean 4

Maintainer: **Vlad George Iftode** (<https://github.com/viftode4>). The proofs were written by
Claude agents (Anthropic) working in the SLIME environment, directed by the maintainer, and checked
by Lean. Licence: CC BY-NC 4.0 (see `LICENSE` and `NOTICE.md`).

**Theorem ([Erdős Problem 1069](https://www.erdosproblems.com/1069); Szemerédi and Trotter 1983).**
There is an absolute constant `C > 0` such that for every set `s` of `n` points of the plane and
every `k` with `2 ≤ k ≤ √n`, the number of lines containing at least `k` points of `s` is at most
`C n² / k³`.

The audited statement is [`Erdos1069Challenge.lean`](Erdos1069Challenge.lean): the statement and
definitions of `google-deepmind/formal-conjectures` (`Erdos1069.erdos_1069`, with `IsLine` and
`richLines`), importing only Mathlib. [`Erdos1069Solution.lean`](Erdos1069Solution.lean) proves it.

## How the proof goes

1. `MathlibExt/Geometry/SzemerediTrotter/PlanarSweep.lean`: a set of straight edges between finitely
   many points that meet only at common vertices has at most `3|V|` edges (a left-to-right sweep,
   after a shear that gives the vertices distinct abscissae).
2. `…/Drawing.lean`, `…/CrossingSampling.lean`, `…/CrossingLemma.lean`: the crossing lemma
   `|E|³ ≤ 64 |V|² cr(G)` for `|E| ≥ 4|V|`, by random vertex sampling (Székely's proof), for
   drawings of graphs by continuous arcs in the plane.
3. `…/IncidenceCounting.lean`, `…/PlaneIncidenceDrawing.lean`, `…/IncidenceBound.lean` and
   `MathlibExt/Geometry/SzemerediTrotter.lean`: the incidence graph of `m` points and `n` lines
   drawn with straight segments has at most `n²` crossings, which gives the Szemerédi–Trotter bound
   `C (m^(2/3) n^(2/3) + m + n)` for points and lines of `EuclideanSpace ℝ (Fin 2)`.
4. `MathlibExt/Geometry/RichLinesSzemerediTrotterErdosProblem1069.lean`: from the incidence bound,
   the number of `k`-rich lines through two points of the set is `O(n² / k³)`.
5. `Erdos1069Solution.lean`: for `k ≥ 2` the lines containing at least `k` points of the set are
   exactly the lines through two of its points that contain at least `k` points, so the bound of
   step 4 is the statement of the Challenge.

`#print axioms Erdos1069.erdos_1069` lists `propext`, `Classical.choice` and `Quot.sound` only;
there is no `sorry` in the Solution or in any module it imports.

## Build

`lake build` (Lean `v4.36.0`, Mathlib `fc4f59e577fb`). The mechanical check is the Palomar
preflight workflow in `.github/workflows/palomar-preflight.yml`.
