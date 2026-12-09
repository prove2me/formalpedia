-- Prove2me | solution 1 for Noba2021.Bridges.cosineAverageTendstoOne
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:51:35.071684+00:00
-- url     : https://prove2.me/submissions/8221d01d-b6b5-4d56-9006-7bacdae9226c

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (z : ℝ) (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => ∫⁻ t in Ioc (0:ℝ) ((n:ℝ)+1),
      ENNReal.ofReal ((1-Real.cos (t*z))/((n:ℝ)+1)) ∂volume) atTop (𝓝 1) := by
  let k (n : ℕ) := (n:ℝ)+1
  have hk (n : ℕ) : 0 < k n := by unfold k; positivity
  have he (n : ℕ) : (∫⁻ t in Ioc (0:ℝ) (k n),
        ENNReal.ofReal ((1-Real.cos (t*z))/k n) ∂volume) =
      ENNReal.ofReal (1-(Real.sin (k n*z)/z)/k n) := by
    have hc : Continuous (fun t : ℝ => (1-Real.cos (t*z))/k n) := by fun_prop
    have hi : IntegrableOn (fun t : ℝ => (1-Real.cos (t*z))/k n) (Ioc 0 (k n)) :=
      (hc.intervalIntegrable _ _).1
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fun t => div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hk n).le))]
    congr 1
    have hi' : IntervalIntegrable (fun t : ℝ => Real.cos (t*z)) volume 0 (k n) :=
      (by fun_prop : Continuous (fun t : ℝ => Real.cos (t*z))).intervalIntegrable _ _
    have hcos : (∫ u in (0:ℝ)..k n, Real.cos (u*z)) = Real.sin (k n*z)/z := by
      have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => Real.sin (t*z)/z) (f' := fun t => Real.cos (t*z))
        (a := 0) (b := k n) (fun u _ => ?_) hi'
      · simpa only [zero_mul,Real.sin_zero,zero_div,sub_zero] using H
      · have hd : HasDerivAt (fun t : ℝ => t*z) z u := by
          simpa only [id_eq,one_mul] using (hasDerivAt_id u).mul_const z
        simpa only [mul_div_cancel_right₀ _ hz] using hd.sin.div_const z
    rw [← intervalIntegral.integral_of_le (hk n).le,intervalIntegral.integral_div,
      intervalIntegral.integral_sub intervalIntegrable_const hi',intervalIntegral.integral_const,
      hcos,sub_zero,smul_eq_mul,mul_one]
    rw [sub_div,div_self (hk n).ne']
  have hlimk : Tendsto k atTop atTop := by
    exact tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ k n from le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n => (Real.sin (k n*z)/z)/k n) atTop (𝓝 0) := by
    have hh := ((tendsto_inv_atTop_zero.comp hlimk).const_mul (|z|⁻¹))
    have hh' : Tendsto (fun n => |z|⁻¹*(k n)⁻¹) atTop (𝓝 (0:ℝ)) := by simpa using hh
    apply squeeze_zero_norm' (f := fun n => (Real.sin (k n*z)/z)/k n) ?_ hh'
    refine Eventually.of_forall (fun n => ?_)
    rw [Real.norm_eq_abs,abs_div,abs_div,abs_of_pos (hk n),div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (k n*z)) (inv_nonneg.mpr (abs_nonneg z)))
      (inv_nonneg.mpr (hk n).le)
  have htend : Tendsto (fun n => ENNReal.ofReal (1-(Real.sin (k n*z)/z)/k n)) atTop (𝓝 1) := by
    simpa only [sub_zero,ENNReal.ofReal_one,Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto (1-0)).comp (tendsto_const_nhds.sub hsmall)
  exact htend.congr (fun n => (he n).symm)
