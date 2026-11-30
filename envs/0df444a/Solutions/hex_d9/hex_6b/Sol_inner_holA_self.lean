-- Prove2me | solution 1 for inner_holA_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:31:42.899031+00:00
-- url     : https://prove2.me/submissions/c8609fbf-3fc3-43f6-b9c1-29cedc0f0d18

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_0f.hex_24.Thm_inner_projE0_self
public import Theorems.hex_ca.hex_dd.Thm_continuousOn_holA_integrand


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (k : ℝ)
theorem _root_.solution {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) (z : L2N) :
    ⟪z, holA G k r z⟫_ℂ =
      ((∫ θ in (0 : ℝ)..(2 * π), jac G r θ * ‖holW G k r θ z 0‖ ^ 2 : ℝ) : ℂ) := by
  let L : (L2N →L[ℂ] L2N) →L[ℝ] ℂ :=
    ((innerSL ℂ z).comp (ContinuousLinearMap.apply ℂ L2N z)).restrictScalars ℝ
  have hL : ∀ T : L2N →L[ℂ] L2N, L T = ⟪z, T z⟫_ℂ := fun T => rfl
  have hint : IntervalIntegrable (fun θ => ((jac G r θ : ℝ) : ℂ) •
      (star (holW G k r θ) * projE0 * holW G k r θ)) volume 0 (2 * π) :=
    (continuousOn_holA_integrand k hG hr).intervalIntegrable_of_Icc (by positivity)
  rw [← hL, holA, ← L.intervalIntegral_comp_comm hint, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [hL, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, inner_smul_right,
    ContinuousLinearMap.star_eq_adjoint]
  rw [ContinuousLinearMap.adjoint_inner_right, inner_projE0_self]
  push_cast; ring
