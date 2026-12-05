-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.unit_continuation_forbids_failure_reward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:48:04.816267+00:00
-- url     : https://prove2.me/submissions/5f136032-9386-446e-8917-6c789729fb35

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (u d : Ω → ℝ≥0∞) (E : Set Ω) (hE : MeasurableSet E) (huM : AEMeasurable u P)
    (hu : ∀ w, u w ≤ 1) (hu0 : ∀ w ∈ E, u w = 0)
    (hd0 : ∀ w ∉ E, d w = 0) :
    (∫⁻ w, u w ∂P) < 1 ∨ (∫⁻ w, d w ∂P) = 0 := by
  let ι := E.indicator (fun _ : Ω => (1 : ℝ≥0∞))
  have hι : Measurable ι := measurable_const.indicator hE
  have hb : ∀ w, u w + ι w ≤ 1 := by
    intro w
    by_cases hw : w ∈ E
    · simp [ι, hw, hu0 w hw]
    · simpa [ι, hw] using hu w
  have he : (∫⁻ w, u w + ι w ∂P) = (∫⁻ w, u w ∂P) + P E := by
    rw [lintegral_add_left' huM, lintegral_indicator_const hE]
    simp
  have hp : (∫⁻ w, u w ∂P) + P E ≤ 1 := by
    rw [← he]
    exact (lintegral_mono hb).trans (by simp)
  by_cases hl : (∫⁻ w, u w ∂P) < 1
  · exact Or.inl hl
  refine Or.inr ?_
  have h₁ : (∫⁻ w, u w ∂P) = 1 :=
    le_antisymm ((le_add_right le_rfl).trans hp) (le_of_not_gt hl)
  have hp' : (1 : ℝ≥0∞) + P E ≤ 1 + 0 := by simpa only [h₁, add_zero] using hp
  have hz : P E = 0 := le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hp') zero_le
  have hzero : ∀ᵐ w ∂P, d w = 0 := by
    filter_upwards [(ae_iff.mpr (by simpa using hz) : ∀ᵐ w ∂P, w ∉ E)] with w hw
    exact hd0 w hw
  rw [lintegral_congr_ae hzero]
  simp
