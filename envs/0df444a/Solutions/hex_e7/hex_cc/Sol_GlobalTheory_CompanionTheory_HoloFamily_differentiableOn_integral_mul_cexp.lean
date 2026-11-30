-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HoloFamily.differentiableOn_integral_mul_cexp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:09:52.919177+00:00
-- url     : https://prove2.me/submissions/abfc7d2f-db86-4bce-ac11-a8d15682fedd

import Mathlib
import Definitions.hex_37.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnLaplaceIntegralRightHalf
import Theorems.hex_27.hex_7b.Thm_GlobalTheory_CompanionTheory_HoloFamily_abs_mul_exp_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HoloFamily
namespace GlobalTheory.CompanionTheory.HoloFamily
theorem _root_.solution
    {X : Type} [MeasurableSpace X] (μ : Measure X) (G : X → ℂ) (L : X → ℝ)
    (hG : AEStronglyMeasurable G μ) (hL : Measurable L)
    (hI : ∀ σ : ℝ, 0 < σ → Integrable (fun x => ‖G x‖ * Real.exp (σ * L x)) μ) :
    DifferentiableOn ℂ (fun u : ℂ => ∫ x, G x * Complex.exp (u * (L x : ℂ)) ∂μ)
      {u : ℂ | 0 < u.re} := by
  intro u₀ hu₀
  have hσ : 0 < u₀.re := hu₀
  set σ := u₀.re with hσdef
  have hLc : Measurable fun x => (L x : ℂ) := Complex.measurable_ofReal.comp hL
  have hmeas : ∀ u : ℂ, AEStronglyMeasurable (fun x => G x * Complex.exp (u * (L x : ℂ))) μ :=
    fun u => hG.mul ((Complex.measurable_exp.comp (hLc.const_mul u)).aestronglyMeasurable)
  have hmeas' : ∀ u : ℂ, AEStronglyMeasurable
      (fun x => G x * (L x : ℂ) * Complex.exp (u * (L x : ℂ))) μ :=
    fun u => (hG.mul hLc.aestronglyMeasurable).mul
      ((Complex.measurable_exp.comp (hLc.const_mul u)).aestronglyMeasurable)
  have hnorm : ∀ (u : ℂ) (x : X), ‖Complex.exp (u * (L x : ℂ))‖ = Real.exp (u.re * L x) := by
    intro u x
    rw [Complex.norm_exp]
    simp
  have hF_int : Integrable (fun x => G x * Complex.exp (u₀ * (L x : ℂ))) μ := by
    refine (hI σ hσ).mono' (hmeas u₀) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, hnorm]
  let bound : X → ℝ := fun x => (4 / σ) * (‖G x‖ * Real.exp (σ / 2 * L x)
    + 2 * (‖G x‖ * Real.exp (σ * L x)) + ‖G x‖ * Real.exp (3 * σ / 2 * L x))
  have hbound : Integrable bound μ :=
    (((hI (σ / 2) (by positivity)).add ((hI σ hσ).const_mul 2)).add
      (hI (3 * σ / 2) (by positivity))).const_mul (4 / σ)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun (u : ℂ) x => G x * Complex.exp (u * (L x : ℂ)))
    (F' := fun (u : ℂ) x => G x * (L x : ℂ) * Complex.exp (u * (L x : ℂ)))
    (x₀ := u₀) (s := Metric.ball u₀ (σ / 4)) (bound := bound)
    (Metric.ball_mem_nhds u₀ (by positivity))
    (Filter.Eventually.of_forall hmeas) hF_int (hmeas' u₀)
    (Filter.Eventually.of_forall fun x u hu => ?_) hbound
    (Filter.Eventually.of_forall fun x u _ => ?_)
  · exact hmain.2.differentiableAt.differentiableWithinAt
  · have hre : |u.re - σ| < σ / 4 := by
      have h1 : ‖u - u₀‖ < σ / 4 := by simpa [dist_eq_norm] using hu
      have h2 : |(u - u₀).re| ≤ ‖u - u₀‖ := Complex.abs_re_le_norm _
      rw [Complex.sub_re] at h2
      exact lt_of_le_of_lt h2 h1
    have hab := abs_lt.mp hre
    have hb := abs_mul_exp_le σ u.re (L x) hσ (by linarith [hab.1]) (by linarith [hab.2])
    have hnG := norm_nonneg (G x)
    calc ‖G x * (L x : ℂ) * Complex.exp (u * (L x : ℂ))‖
        = ‖G x‖ * (|L x| * Real.exp (u.re * L x)) := by
          rw [norm_mul, norm_mul, hnorm, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      _ ≤ ‖G x‖ * ((4 / σ) * (Real.exp (σ / 2 * L x) + 2 * Real.exp (σ * L x)
            + Real.exp (3 * σ / 2 * L x))) := mul_le_mul_of_nonneg_left hb hnG
      _ = bound x := by simp only [bound]; ring
  · have h1 : HasDerivAt (fun w : ℂ => w * (L x : ℂ)) (L x : ℂ) u := by
      simpa using (hasDerivAt_id u).mul_const (L x : ℂ)
    exact ((h1.cexp).const_mul (G x)).congr_deriv (by ring)
end GlobalTheory.CompanionTheory.HoloFamily
