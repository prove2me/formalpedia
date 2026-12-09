-- Prove2me | solution 1 for Noba2021.Bridges.cosineProbabilityQuantitative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:11:27.950597+00:00
-- url     : https://prove2.me/submissions/48d54a7a-5c48-4c08-a047-91df6e1efb42

import Theorems.hex_6e.hex_18.Thm_Noba2021_Bridges_truncatedCosineMomentLower
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∫⁻ z, ENNReal.ofReal |z| ∂μ) ≤
      1 + (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, ENNReal.ofReal ((1-Real.cos (t*z))/t^2) ∂μ) / c := by
  let c : ℝ := (1-Real.cos (1/2))/2
  have hc : 0 < c := by
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ 0 by norm_num)
      (show (1/2:ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
      (show (0:ℝ) < 1/2 by norm_num)
    simp only [Real.cos_zero] at hh
    dsimp [c]
    linarith
  refine ⟨ENNReal.ofReal c,ENNReal.ofReal_pos.mpr hc,ENNReal.ofReal_lt_top,?_⟩
  intro μ inst
  let f (t z : ℝ) := ENNReal.ofReal ((1-Real.cos (t*z))/t^2)
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f
    fun_prop
  let S := {z : ℝ | 1 ≤ |z|}
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_abs
  have hl : ENNReal.ofReal c * (∫⁻ z in S, ENNReal.ofReal |z| ∂μ) ≤
      ∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, f t z ∂μ := by
    rw [← lintegral_const_mul _ (show Measurable (fun z : ℝ => ENNReal.ofReal |z|) from ENNReal.measurable_ofReal.comp measurable_abs)]
    rw [lintegral_lintegral_swap (μ:= volume.restrict (Ioc 0 1)) (ν:=μ) hf.aemeasurable]
    calc
      _ ≤ ∫⁻ z in S, ∫⁻ t in Ioc (0:ℝ) 1, f t z ∂volume ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hSm] with z hz
        rw [← ENNReal.ofReal_mul hc.le]
        exact Noba2021.Bridges.truncatedCosineMomentLower z hz
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  have hsmall : (∫⁻ z in Sᶜ, ENNReal.ofReal |z| ∂μ) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ in Sᶜ, (1 : ℝ≥0∞) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hSm.compl] with z hz
        have hz' : ¬ 1 ≤ |z| := hz
        simpa using ENNReal.ofReal_le_ofReal (lt_of_not_ge hz').le
      _ ≤ 1 := by
        rw [lintegral_const, Measure.restrict_apply_univ,one_mul]
        exact (measure_mono (subset_univ _)).trans (by simp)
  have hlarge : (∫⁻ z in S, ENNReal.ofReal |z| ∂μ) ≤
      (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, f t z ∂μ) / ENNReal.ofReal c := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hc).ne')
    (Or.inl ENNReal.ofReal_ne_top)).2 (by rw [mul_comm]; exact hl)
  rw [← lintegral_add_compl _ hSm,add_comm]
  exact add_le_add hsmall hlarge
