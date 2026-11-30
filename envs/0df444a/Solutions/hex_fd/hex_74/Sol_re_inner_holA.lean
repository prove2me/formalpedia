-- Prove2me | solution 1 for re_inner_holA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:37.821139+00:00
-- url     : https://prove2.me/submissions/e101b334-535d-4fc6-a8d1-860970079509

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_e4.hex_ea.Thm_re_inner_projE0
public import Theorems.hex_ca.hex_dd.Thm_continuousOn_holA_integrand

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (z : L2N) :
    RCLike.re ⟪z, holA G k r z⟫_ℂ = ∫ θ in (0 : ℝ)..(2 * π), jac G r θ * ‖holW G k r θ z 0‖ ^ 2 := by
  let L : (L2N →L[ℂ] L2N) →L[ℝ] ℝ :=
    RCLike.reCLM.comp (((innerSL ℂ z).comp (ContinuousLinearMap.apply ℂ L2N z)).restrictScalars ℝ)
  have hL : ∀ T : L2N →L[ℂ] L2N, L T = RCLike.re ⟪z, T z⟫_ℂ := fun T => rfl
  have hint : IntervalIntegrable (fun θ => ((jac G r θ : ℝ) : ℂ) •
      (star (holW G k r θ) * projE0 * holW G k r θ)) volume 0 (2 * π) :=
    (continuousOn_holA_integrand k hG hr).intervalIntegrable_of_Icc (by positivity)
  rw [← hL, holA, ← L.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [hL, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, inner_smul_right,
    ContinuousLinearMap.star_eq_adjoint]
  rw [ContinuousLinearMap.adjoint_inner_right, RCLike.re_to_complex, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex, re_inner_projE0]
