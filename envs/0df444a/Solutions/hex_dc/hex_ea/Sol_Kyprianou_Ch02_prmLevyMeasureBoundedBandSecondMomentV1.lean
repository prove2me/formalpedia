-- Prove2me | solution 1 for Kyprianou.Ch02.prmLevyMeasureBoundedBandSecondMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T15:38:31.743862+00:00
-- url     : https://prove2.me/submissions/6b8f0abf-d27c-49cf-b27e-9bc451c6786e

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false


theorem solution
    (ν : Measure ℝ) (hν : ProbabilityTheory.IsLevyMeasure ν)
    {B : Set ℝ} (hBmeas : MeasurableSet B) (hB : ∀ x ∈ B, |x| < 1) :
    MemLp (fun x : ℝ => x) 2 (ν.restrict B) := by
  have hconv : ∀ a : ℝ, (‖a‖ₑ) ^ (2 : ℝ) = ENNReal.ofReal (a ^ 2) := by
    intro a
    rw [Real.enorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg a),
        ENNReal.rpow_ofNNReal (M := NNReal.mk |a| (abs_nonneg a)) (by norm_num),
        ENNReal.ofReal_eq_coe_nnreal (sq_nonneg a)]
    apply congrArg ENNReal.ofNNReal
    apply (NNReal.coe_inj).mp
    simp [NNReal.coe_pow, NNReal.coe_rpow, NNReal.coe_mk]
  constructor
  · exact Continuous.aestronglyMeasurable continuous_id
  · rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := (2 : ℝ≥0∞)) (by simp) (by simp)]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    simp_rw [hconv]
    have h1 : ∫⁻ a, ENNReal.ofReal (a ^ 2) ∂(ν.restrict B)
        = ∫⁻ a, B.indicator (fun a => ENNReal.ofReal (a ^ 2)) a ∂ν := by
      symm
      exact MeasureTheory.lintegral_indicator hBmeas _
    rw [h1]
    have hle : (∫⁻ a, B.indicator (fun a => ENNReal.ofReal (a ^ 2)) a ∂ν)
        ≤ ∫⁻ a, ENNReal.ofReal (min 1 (a ^ 2)) ∂ν := by
      refine MeasureTheory.lintegral_mono ?_
      intro a
      by_cases ha : a ∈ B
      · simp only [Set.indicator_of_mem ha]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : a ^ 2 ≤ 1 := by
          have habs : |a| < 1 := hB a ha
          nlinarith [sq_abs a, abs_nonneg a]
        exact le_min hsq le_rfl
      · have hz : B.indicator (fun a => ENNReal.ofReal (a ^ 2)) a = 0 := by
          simp [Set.indicator, ha]
        rw [hz]
        exact bot_le
    exact lt_of_le_of_lt hle hν.2
