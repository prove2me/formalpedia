-- Prove2me | solution 1 for Kyprianou.Ch06.expClockResidualRewardFactorisation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:12:30.347775+00:00
-- url     : https://prove2.me/submissions/c5d60c80-096b-4975-b1fe-fa4ff9980841

import Theorems.hex_fd.hex_8f.Thm_AvramDividend_Classical_exp_clock_residual_density_lintegral_shift_ws01d
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.FunProp
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Memorylessness and a stopped product law factor the nonnegative residual-clock reward. -/
theorem solution
    {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (m : Measure A) [IsFiniteMeasure m] (n : Measure B) [IsFiniteMeasure n]
    (p : ℝ) (hp : 0 < p)
    (age : A → NNReal) (ha : Measurable age)
    (weight : A → ENNReal) (hw : Measurable weight)
    (reward : B × ℝ → ENNReal) (hr : Measurable reward) :
    (∫⁻ z : (A × B) × ℝ,
      if (age z.1.1 : ℝ) ≤ z.2 then weight z.1.1 *
        reward (z.1.2,z.2 - (age z.1.1 : ℝ)) else 0
      ∂((m.prod n).prod (expMeasure p))) =
      (∫⁻ a, ENNReal.ofReal (Real.exp (-(p*(age a:ℝ)))) * weight a ∂m) *
      (∫⁻ z : B × ℝ, reward z ∂(n.prod (expMeasure p))) := by
  classical
  let _ : IsProbabilityMeasure (expMeasure p) := isProbabilityMeasure_expMeasure hp
  let g (z : (A × B) × ℝ) := if (age z.1.1 : ℝ) ≤ z.2 then
    weight z.1.1 * reward (z.1.2,z.2-(age z.1.1:ℝ)) else 0
  have hg : Measurable g := by
    apply Measurable.ite
    · exact measurableSet_le (NNReal.continuous_coe.measurable.comp
        (ha.comp (measurable_fst.comp measurable_fst))) measurable_snd
    · exact (hw.comp (measurable_fst.comp measurable_fst)).mul
        (hr.comp ((measurable_snd.comp measurable_fst).prodMk
          (measurable_snd.sub (NNReal.continuous_coe.measurable.comp
            (ha.comp (measurable_fst.comp measurable_fst))))))
    · exact measurable_const
  change (∫⁻ z, g z ∂((m.prod n).prod (expMeasure p))) = _
  rw [lintegral_prod _ hg.aemeasurable]
  have hshift (z : A × B) :
      (∫⁻ t, g (z,t) ∂expMeasure p) =
        (ENNReal.ofReal (Real.exp (-(p*(age z.1:ℝ)))) * weight z.1) *
          ∫⁻ u, reward (z.2,u) ∂expMeasure p := by
    have hrz : Measurable (fun t : ℝ => reward (z.2,t)) :=
      hr.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ t, (if (age z.1:ℝ) ≤ t then weight z.1 *
      reward (z.2,t-(age z.1:ℝ)) else 0) ∂expMeasure p) = _
    have hpd : Measurable (exponentialPDF p) :=
      (measurable_exponentialPDFReal p).ennreal_ofReal
    change (∫⁻ t, _ ∂volume.withDensity (exponentialPDF p)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hpd
      (show Measurable (fun t : ℝ => if (age z.1:ℝ) ≤ t then weight z.1 *
        reward (z.2,t-(age z.1:ℝ)) else 0) from hg.comp (measurable_const.prodMk measurable_id))]
    simp only [Pi.mul_apply]
    have he : (fun t : ℝ => exponentialPDF p t *
        (if (age z.1:ℝ) ≤ t then weight z.1 * reward (z.2,t-(age z.1:ℝ)) else 0)) =
        fun t => weight z.1 * (if (age z.1:ℝ) ≤ t then
          exponentialPDF p t * reward (z.2,t-(age z.1:ℝ)) else 0) := by
      funext t
      split_ifs <;> simp [mul_left_comm]
    have hm : Measurable (fun t : ℝ => if (age z.1:ℝ) ≤ t then
        exponentialPDF p t * reward (z.2,t-(age z.1:ℝ)) else 0) :=
      Measurable.ite (measurableSet_le measurable_const measurable_id)
        (hpd.mul (hrz.comp (measurable_id.sub measurable_const))) measurable_const
    rw [he,lintegral_const_mul _ hm,
      AvramDividend.Classical.exp_clock_residual_density_lintegral_shift_ws01d
        p hp (age z.1) (fun t => reward (z.2,t)) hrz]
    change _ = _ * ∫⁻ u, _ ∂volume.withDensity (exponentialPDF p)
    rw [lintegral_withDensity_eq_lintegral_mul _ hpd hrz]
    simp only [Pi.mul_apply, mul_comm (exponentialPDF p _)]
    ac_rfl
  simp_rw [hshift]
  have hf : Measurable (fun a : A => ENNReal.ofReal (Real.exp (-(p*(age a:ℝ)))) *
    weight a) := by fun_prop
  have hR : Measurable (fun b : B => ∫⁻ u, reward (b,u) ∂expMeasure p) :=
    (show Measurable (Function.uncurry (fun (b : B) (u : ℝ) => reward (b,u))) from hr).lintegral_prod_right
  rw [lintegral_prod _ (show Measurable (fun z : A × B =>
    (ENNReal.ofReal (Real.exp (-(p*(age z.1:ℝ)))) * weight z.1) *
      ∫⁻ u, reward (z.2,u) ∂expMeasure p) from
      (hf.comp measurable_fst).mul (hR.comp measurable_snd)).aemeasurable]
  simp_rw [lintegral_const_mul _ hR]
  rw [lintegral_mul_const _ hf, ← lintegral_prod _ hr.aemeasurable]
