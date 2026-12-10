-- Prove2me | solution 1 for Mata2024.Bridges.exponentialDiscountStrict
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:32:59.767662+00:00
-- url     : https://prove2.me/submissions/2aebdd62-7fcf-418b-bf82-611e3f956e59

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (q rate : ℝ) (hq : 0 < q) (hl : 0 < rate) :
    (∫⁻ t, ENNReal.ofReal (Real.exp (-q*t)) ∂expMeasure rate) < 1 := by
  let μ := expMeasure rate
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hl
  let w (t : ℝ) := Real.exp (-q*t)
  have he : μ (Iic (0:ℝ)) = 0 := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) ENNReal.zero_ne_top).mp
    rw [ENNReal.toReal_zero,← measureReal_def]
    change (expMeasure rate).real (Iic (0:ℝ)) = 0
    rw [← cdf_eq_real,cdf_expMeasure_eq hl]
    simp
  have hp : ∀ᵐ t ∂μ, 0 < t := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp he] with t ht
    exact lt_of_not_ge ht
  have hlt : ∀ᵐ t ∂μ, w t < 1 := hp.mono fun t ht =>
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hq) ht)
  have hB : Integrable w μ := by
    apply Integrable.of_bound ((show Measurable w by unfold w; fun_prop).aestronglyMeasurable)
      1
    filter_upwards [hlt] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact ht.le
  let W (t : ℝ) := 1-w t
  have hW : Integrable W μ := (integrable_const _).sub hB
  have hPos : 0 < ∫ t,W t ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae (hlt.mono fun t ht => sub_nonneg.mpr ht.le) hW).mpr
    have H : ∀ᵐ t ∂μ, t ∈ Function.support W := by
      exact hlt.mono (fun t ht => (sub_pos.mpr ht).ne')
    have hw : Measurable W := by unfold W w; fun_prop
    have hs : MeasurableSet (Function.support W) := (measurableSet_singleton (0:ℝ)).compl.preimage hw
    rw [(mem_ae_iff_prob_eq_one hs).mp H]
    exact zero_lt_one
  change 0 < (∫ t, (1:ℝ)-w t ∂μ) at hPos
  rw [integral_sub (integrable_const 1) hB,integral_const,probReal_univ,one_smul] at hPos
  change (∫⁻ t, ENNReal.ofReal (w t) ∂μ) < 1
  rw [← ofReal_integral_eq_lintegral_ofReal hB (Eventually.of_forall (fun t => Real.exp_nonneg _)),← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (sub_pos.mp hPos)
