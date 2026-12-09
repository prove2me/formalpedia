-- Prove2me | solution 1 for NDLEnergy.lagrange_cauchy_schwarz_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T15:01:36.846581+00:00
-- url     : https://prove2.me/submissions/a0eb8373-f89d-4386-8862-ee11ff300150

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy
theorem solution (xs : List Int) :
    2 * ((xs.length : Int) * sumSqInt xs - sumInt xs * sumInt xs) = pairDiffSq xs xs ∧
      sumInt xs * sumInt xs ≤ (xs.length : Int) * sumSqInt xs := by
  have rowc : ∀ (a : Int) (ys : List Int), pairDiffSqRow a ys = (ys.length : Int) * (a * a) - 2 * a * sumInt ys + sumSqInt ys := by
    intro a ys
    induction ys with
    | nil => simp [pairDiffSqRow, sumInt, sumSqInt]
    | cons y ys ih =>
      simp only [pairDiffSqRow, sumInt, sumSqInt, List.length_cons, ih]
      push_cast
      grind
  have pc : ∀ (xs ys : List Int), pairDiffSq xs ys =
      (ys.length : Int) * sumSqInt xs - 2 * sumInt xs * sumInt ys + (xs.length : Int) * sumSqInt ys := by
    intro xs ys
    induction xs with
    | nil => simp [pairDiffSq, sumInt, sumSqInt]
    | cons x xs ih =>
      simp only [pairDiffSq, sumInt, sumSqInt, List.length_cons, ih, rowc]
      push_cast
      grind
  have rownn : ∀ (a : Int) (ys : List Int), 0 ≤ pairDiffSqRow a ys := by
    intro a ys
    induction ys with
    | nil => simp [pairDiffSqRow]
    | cons y ys ih =>
      simp only [pairDiffSqRow]
      have h : 0 ≤ (a - y) * (a - y) := by
        rcases Int.le_total 0 (a - y) with h | h
        · exact Int.mul_nonneg h h
        · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
      omega
  have nn : ∀ (xs ys : List Int), 0 ≤ pairDiffSq xs ys := by
    intro xs ys
    induction xs with
    | nil => simp [pairDiffSq]
    | cons x xs ih =>
      simp only [pairDiffSq]
      have := rownn x ys
      omega
  have e : 2 * ((xs.length : Int) * sumSqInt xs - sumInt xs * sumInt xs) = pairDiffSq xs xs := by
    rw [pc]; grind
  refine ⟨e, ?_⟩
  have := nn xs xs
  omega
