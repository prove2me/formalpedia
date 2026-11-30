-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.recover_both_events
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:31:15.574979+00:00
-- url     : https://prove2.me/submissions/42277b0d-3873-4b28-bce2-33f2070c9f08

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Big Miss : Set Ω) (hB : MeasurableSet Big) (hM : MeasurableSet Miss) (n C d : ℝ)
    (h1 : μ.real Big ≤ C / Real.log n) (h2 : μ.real (Miss \ Big) ≤ n ^ (-d)) :
    1 - (C / Real.log n + n ^ (-d)) ≤ μ.real (Bigᶜ ∩ Missᶜ) := by
  have hu : μ.real (Big ∪ Miss) ≤ C / Real.log n + n ^ (-d) := by
    have : Big ∪ Miss = Big ∪ (Miss \ Big) := by
      ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto
    rw [this]
    calc μ.real (Big ∪ (Miss \ Big)) ≤ μ.real Big + μ.real (Miss \ Big) := measureReal_union_le _ _
      _ ≤ _ := add_le_add h1 h2
  have hc : Bigᶜ ∩ Missᶜ = (Big ∪ Miss)ᶜ := by rw [Set.compl_union]
  rw [hc, probReal_compl_eq_one_sub (hB.union hM)]
  linarith
