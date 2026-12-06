/-
Copyright (c) 2026 Vlad George Iftode. All rights reserved.
Released under the CC BY-NC 4.0 license as described in the file LICENSE.
Authors: SLIME agents (Claude), directed by Vlad George Iftode

The lemmas `isLine_pair` and `line_pair_eq` follow the helper lemmas of the same name in
`FormalConjectures/ErdosProblems/211.lean` of google-deepmind/formal-conjectures
(Copyright 2026 The Formal Conjectures Authors, Apache 2.0).
-/
module

public import MathlibExt.Geometry.RichLinesSzemerediTrotterErdosProblem1069

/-!
# Proof of Erdős Problem 1069

The statement is in `Erdos1069Challenge.lean`. The bound `MathlibExt.Geometry.…Wanted.richLinesBound`
is proved in `MathlibExt/Geometry/RichLinesSzemerediTrotterErdosProblem1069.lean` from the
Szemerédi–Trotter theorem (`MathlibExt/Geometry/SzemerediTrotter.lean`, proved through the
crossing lemma in `MathlibExt/Geometry/SzemerediTrotter/`). That file counts lines `line[ℝ, p, q]`
through two distinct points of the set. This file shows that for `k ≥ 2` these are exactly the
lines (`IsLine`) containing at least `k` points of the set, and transfers the bound.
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

/-- A span of two distinct points is a geometric line. -/
theorem isLine_pair {a b : ℝ²} (hab : a ≠ b) : IsLine (line[ℝ, a, b]) := by
  unfold IsLine
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

/-- Two distinct points on a geometric line span the whole line. -/
theorem line_pair_eq {a b : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact (isLine_pair hab).trans hL.symm

/-- For `k ≥ 2`, the `k`-rich lines are the lines through two distinct points of `s` that contain
at least `k` points of `s`. -/
theorem richLines_eq (s : Finset ℝ²) {k : ℕ} (hk : 2 ≤ k) :
    richLines s k =
      MathlibExt.Geometry.RichLinesSzemerediTrotterErdosProblem1069Wanted.richLines s k := by
  ext L
  simp only [richLines,
    MathlibExt.Geometry.RichLinesSzemerediTrotterErdosProblem1069Wanted.richLines,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hL, hcard⟩
    refine ⟨?_, hcard⟩
    have h2 : 1 < ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard := hk.trans hcard
    obtain ⟨a, b, ⟨has, haL⟩, ⟨hbs, hbL⟩, hab⟩ :=
      (Set.one_lt_ncard_iff (s.finite_toSet.inter_of_left _)).mp h2
    exact ⟨a, has, b, hbs, hab, (line_pair_eq hL haL hbL hab).symm⟩
  · rintro ⟨⟨p, -, q, -, hpq, rfl⟩, hcard⟩
    exact ⟨isLine_pair hpq, hcard⟩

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
  obtain ⟨C, hC⟩ :=
    MathlibExt.Geometry.RichLinesSzemerediTrotterErdosProblem1069Wanted.richLinesBound_holds
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  rintro n k s rfl hk hkn
  rw [richLines_eq s hk]
  have h := hC s k hk hkn
  refine h.trans ?_
  have hpos : 0 < (k : ℝ) ^ 3 := by positivity
  gcongr
  exact le_max_left _ _

end Erdos1069
