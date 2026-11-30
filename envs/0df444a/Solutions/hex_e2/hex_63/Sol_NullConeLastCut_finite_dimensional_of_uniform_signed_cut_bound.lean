-- Prove2me | solution 1 for NullConeLastCut.finite_dimensional_of_uniform_signed_cut_bound
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T00:42:27.411915+00:00
-- url     : https://prove2.me/submissions/05851bf4-1bd2-4f09-b5f6-6234918fe4cf

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-- Michael Basala's complete-cycle bound, expressed using the existing
Prove2Me signed-growth hypothesis. -/
theorem solution
    {H Cycle : Type*} [AddCommGroup H] [Module ℂ H]
    (Z : Finset Cycle → ℝ) {margin lower : ℝ} (positive : 0 < margin)
    (infinitely_many_cycles : ¬ FiniteDimensional ℂ H → Infinite Cycle)
    (negative_growth : ¬ FiniteDimensional ℂ H →
      ∀ P : Finset Cycle, P.Nonempty → Z P ≤ -margin * (P.card : ℝ))
    (uniform_lower : ∀ P : Finset Cycle, P.Nonempty → lower ≤ Z P) :
    FiniteDimensional ℂ H := by
  classical
  by_contra infiniteDim
  letI := infinitely_many_cycles infiniteDim
  obtain ⟨n, hn⟩ := exists_nat_gt (-lower / margin)
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq Cycle (n + 1)
  have nonempty : P.Nonempty := Finset.card_pos.mp (by omega)
  have growth := (uniform_lower P nonempty).trans (negative_growth infiniteDim P nonempty)
  have past := (div_lt_iff₀ positive).mp hn
  rw [hP, Nat.cast_add, Nat.cast_one] at growth
  nlinarith
