-- Prove2me | solution 1 for Noba2018.Periodic.pickReciprocal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:41:17.801485+00:00
-- url     : https://prove2.me/submissions/d95b25af-0230-4bc1-97c7-757588cb2298

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic
import Theorems.hex_8d.hex_ef.Thm_Noba2018_Periodic_pickKernelImaginaryPart
import Theorems.hex_be.hex_15.Thm_Noba2018_Periodic_pickIntegralAnalytic

open Noba2018.Periodic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The reciprocal of the positive-growth Bernstein quotient satisfies the
exact analytic and sign hypotheses of compact Stieltjes representation. -/
theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ t ∂μ, 0 < t)
    (d k : ℝ) (hd : 0 < d) (hk : 0 ≤ k) :
    let F (z : ℂ) (t : ℝ) := z*(1+(t:ℂ))/(z+(t:ℂ))
    let G (z : ℂ) := (d:ℂ)+(k:ℂ)*z+∫ t, F z t ∂μ
    let R (z : ℂ) := (G z)⁻¹
    AnalyticOnNhd ℂ R {z | 0 < z.im} ∧
    (∀ z : ℂ, 0 < z.im → (R z).im ≤ 0) ∧
    (∀ x : ℝ, 0 < x → AnalyticAt ℂ R (x:ℂ) ∧ (R (x:ℂ)).im = 0 ∧ 0 < (R (x:ℂ)).re) ∧
    ∀ x : ℝ, 0 < x → (R (x:ℂ)).re = (d+k*x+∫ t, x*(1+t)/(x+t) ∂μ)⁻¹ := by
  let F (z : ℂ) (t : ℝ) := z*(1+(t:ℂ))/(z+(t:ℂ))
  let G (z : ℂ) := (d:ℂ)+(k:ℂ)*z+∫ t, F z t ∂μ
  let R (z : ℂ) := (G z)⁻¹
  let D : Set ℂ := {z | 0 < z.im ∨ 0 < z.re}
  obtain ⟨hF,hI⟩ := pickIntegralAnalytic μ hμ
  have hGA (z : ℂ) (hz : z ∈ D) : AnalyticAt ℂ G z :=
    (by fun_prop : AnalyticAt ℂ (fun z : ℂ => (d:ℂ)+(k:ℂ)*z) z).add (hF z hz)
  have hFI (z : ℂ) (hz : 0 < z.im) : ∀ᵐ t ∂μ, 0 < (F z t).im := by
    filter_upwards [hμ] with t ht
    have hb : (F z t).im = (1+t)*(z/(z+(t:ℂ))).im := by
      have he : F z t = ((1+t : ℝ):ℂ)*(z/(z+(t:ℂ))) := by
        unfold F
        push_cast
        ring
      rw [he]
      simp [Complex.mul_im]
    rw [hb]
    exact mul_pos (add_pos zero_lt_one ht) (pickKernelImaginaryPart z t hz ht).2
  have hGI (z : ℂ) (hz : 0 < z.im) : 0 ≤ (G z).im ∧ G z ≠ 0 := by
    have hi0 := hI z (Or.inl hz)
    have he : (G z).im = k*z.im+∫ t, (F z t).im ∂μ := by
      unfold G
      simp only [Complex.add_im, Complex.ofReal_im, zero_add,Complex.mul_im,
        Complex.ofReal_re,zero_mul,add_zero]
      rw [show (∫ t, F z t ∂μ).im = ∫ t, (F z t).im ∂μ from
        (Complex.imCLM.integral_comp_comm hi0).symm]
    have hGpos : 0 ≤ (G z).im := by
      rw [he]
      exact add_nonneg (mul_nonneg hk hz.le) (integral_nonneg_of_ae ((hFI z hz).mono fun _ ht => ht.le))
    refine ⟨hGpos,?_⟩
    intro hG0
    have hGI0 : (G z).im = 0 := by rw [hG0, Complex.zero_im]
    rw [he] at hGI0
    have hf0 : (∫ t, (F z t).im ∂μ) = 0 := by
      linarith [mul_nonneg hk hz.le, integral_nonneg_of_ae ((hFI z hz).mono fun _ ht => ht.le)]
    have hki : k = 0 := by
      have hh : k*z.im = 0 := by linarith
      exact (mul_eq_zero.mp hh).resolve_right hz.ne'
    have hint : Integrable (fun t => (F z t).im) μ := Complex.imCLM.integrable_comp hi0
    have hAE := (integral_eq_zero_iff_of_nonneg_ae ((hFI z hz).mono fun _ ht => ht.le) hint).mp hf0
    have hfalse : ∀ᵐ t ∂μ, False := by
      filter_upwards [hAE,hFI z hz] with t ht ht'
      exact ht'.ne' ht
    have hu : μ univ = 0 := by simpa [ae_iff] using hfalse
    have hzero : μ = 0 := Measure.measure_univ_eq_zero.mp hu
    have hd0 : (d:ℂ) = 0 := by simpa [G,hki,hzero] using hG0
    exact hd.ne' (Complex.ofReal_eq_zero.mp hd0)
  have hGre (x : ℝ) (hx : 0 < x) :
      G (x:ℂ) = ((d+k*x+∫ t, x*(1+t)/(x+t) ∂μ : ℝ):ℂ) := by
    have he (t : ℝ) : F (x:ℂ) t = ((x*(1+t)/(x+t) : ℝ):ℂ) := by unfold F; push_cast; ring
    unfold G
    simp only [he,integral_complex_ofReal,Complex.ofReal_add, Complex.ofReal_mul]
  have hRealPos (x : ℝ) (hx : 0 < x) : 0 < d+k*x+∫ t, x*(1+t)/(x+t) ∂μ := by
    have h0 : 0 ≤ ∫ t, x*(1+t)/(x+t) ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [hμ] with t ht
      exact (div_pos (mul_pos hx (add_pos zero_lt_one ht)) (add_pos hx ht)).le
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hd (mul_nonneg hk hx.le)) h0
  change AnalyticOnNhd ℂ R {z | 0 < z.im} ∧ _
  refine ⟨fun z hz => (hGA z (Or.inl hz)).inv (hGI z hz).2, ?_, ?_,?_⟩
  · intro z hz
    change ((G z)⁻¹).im ≤ 0
    rw [Complex.inv_im]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hGI z hz).1) (Complex.normSq_nonneg _)
  · intro x hx
    have hn : G (x:ℂ) ≠ 0 := by rw [hGre x hx]; exact Complex.ofReal_ne_zero.mpr (hRealPos x hx).ne'
    refine ⟨(hGA _ (Or.inr (by simpa using hx))).inv hn,?_⟩
    change ((G (x:ℂ))⁻¹).im = 0 ∧ 0 < ((G (x:ℂ))⁻¹).re
    rw [hGre x hx, ← Complex.ofReal_inv]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact inv_pos.mpr (hRealPos x hx)⟩
  · intro x hx
    change ((G (x:ℂ))⁻¹).re = _
    rw [hGre x hx, ← Complex.ofReal_inv,Complex.ofReal_re]

