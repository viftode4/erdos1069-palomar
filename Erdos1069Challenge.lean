/-
Copyright (c) 2026 Vlad George Iftode. All rights reserved.
Released under the CC BY-NC 4.0 license as described in the file LICENSE.
Authors: SLIME agents (Claude), directed by Vlad George Iftode
-/
module

public import Mathlib

/-!
# Statement: Erdős Problem 1069 (rich lines)

`Erdos1069.erdos_1069` is the statement of Erdős Problem 1069
(<https://www.erdosproblems.com/1069>) as formalized in `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/1069.lean`, Apache 2.0), copied together with the definitions it
uses (`EuclideanGeometry.IsLine` from `FormalConjecturesForMathlib/Geometry/2d.lean` and
`Erdos1069.richLines`; the notation `ℝ²` is local). Given `n` points of the plane and
`2 ≤ k ≤ √n`, the number of lines containing at least `k` of the points is at most `C n² / k³`
for an absolute constant `C > 0`. Szemerédi and Trotter proved it.

It is proved in `Erdos1069Solution.lean` from the Szemerédi–Trotter incidence bound.
-/

@[expose] public section

namespace EuclideanGeometry

/-- A line in the plane: an affine subspace of `ℝ²` whose direction is one-dimensional. -/
def IsLine (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Module.finrank ℝ L.direction = 1

end EuclideanGeometry

namespace Erdos1069

open EuclideanGeometry

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The $k$-rich lines of a finite set `s` of points in the plane: the lines of `ℝ²` which
contain at least $k$ points of `s`. -/
def richLines (s : Finset ℝ²) (k : ℕ) : Set (AffineSubspace ℝ ℝ²) :=
  {L | IsLine L ∧ k ≤ ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard}

/--
Given any $n$ points in $\mathbb{R}^2$, the number of $k$-rich lines (lines which contain
$\geq k$ of the points) is, provided $k\leq n^{1/2}$,
$$\ll \frac{n^2}{k^3}.$$

Erdős describes this as a conjecture of himself, Croft, and Purdy. It was proved by
Szemerédi and Trotter. We take $k \geq 2$, since for $k \leq 1$ there are infinitely
many $k$-rich lines.
-/
theorem erdos_1069 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (s : Finset ℝ²), s.card = n → 2 ≤ k →
      (k : ℝ) ≤ Real.sqrt n →
        ((richLines s k).ncard : ℝ) ≤ C * (n : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
  sorry

end Erdos1069
