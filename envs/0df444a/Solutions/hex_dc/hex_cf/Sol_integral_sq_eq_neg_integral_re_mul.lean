-- Prove2me | solution 1 for integral_sq_eq_neg_integral_re_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:29.865559+00:00
-- url     : https://prove2.me/submissions/6a89842a-4272-4728-a427-f7e9af670fb7

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Metric
theorem _root_.solution (u : ℂ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hc : HasCompactSupport u) :
    ∫ z, (u z) ^ 2 = - ∫ z, z.re * (2 * u z * fderiv ℝ u z 1) := by
  have hd : Differentiable ℝ u := hu.differentiable (by simp)
  have hfc : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hcf : HasCompactSupport (fderiv ℝ u) := hc.fderiv (𝕜 := ℝ)
  have hcu : Continuous u := hu.continuous
  have hsq : HasCompactSupport (fun z => u z ^ 2) :=
    hc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have hprod : HasCompactSupport fun z : ℂ => z.re * (2 * u z * fderiv ℝ u z 1) := by
    apply HasCompactSupport.mul_left
    apply HasCompactSupport.mul_right
    apply HasCompactSupport.mul_left
    exact hc
  have hcont1 : Continuous fun z => fderiv ℝ u z 1 := hfc.clm_apply continuous_const
  have h1 : ∀ z, fderiv ℝ (fun z : ℂ => z.re) z 1 = 1 := by
    intro z
    rw [show (fun z : ℂ => z.re) = Complex.reCLM from rfl, ContinuousLinearMap.fderiv]
    simp
  have h2 : ∀ z, fderiv ℝ (fun z => (u z) ^ 2) z 1 = 2 * u z * fderiv ℝ u z 1 := by
    intro z
    change (fderiv ℝ (u ^ 2) z) 1 = _
    rw [fderiv_pow 2 (hd z)]
    simp
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun z : ℂ => z.re) (g := fun z => (u z) ^ 2) (v := (1 : ℂ)) ?_ ?_ ?_
    (fun _ _ => Complex.reCLM.differentiableAt)
    (fun _ _ => (hd.pow 2).differentiableAt)
  · simp only [h1, h2, one_mul] at key
    rw [key, neg_neg]
  · simp only [h1, one_mul]
    exact (hu.continuous.pow 2).integrable_of_hasCompactSupport hsq
  · simp only [h2]
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hprod
  · refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact hsq.mul_left
