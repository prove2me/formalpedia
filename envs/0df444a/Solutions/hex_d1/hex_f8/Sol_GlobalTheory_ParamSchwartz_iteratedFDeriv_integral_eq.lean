-- Prove2me | solution 1 for GlobalTheory.ParamSchwartz.iteratedFDeriv_integral_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:14:48.519706+00:00
-- url     : https://prove2.me/submissions/f70f74e1-d64e-406c-bd9e-6f75093fea99

import Mathlib
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear
import Theorems.hex_db.hex_61.Thm_GlobalTheory_ParamSchwartz_hasFDerivAt_integral_iter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ParamSchwartz
variable {Ω E F' : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
namespace GlobalTheory.ParamSchwartz
theorem _root_.solution (g : Ω → E → F') (hg : ∀ t, ContDiff ℝ ∞ (g t))
    (hmeas : ∀ (n : ℕ) y, AEStronglyMeasurable (fun t => iteratedFDeriv ℝ n (g t) y) μ)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Integrable (b n) μ)
    (hbd : ∀ n t y, ‖iteratedFDeriv ℝ n (g t) y‖ ≤ b n t) (k : ℕ) :
    iteratedFDeriv ℝ k (fun y => ∫ t, g t y ∂μ) = fun y => ∫ t, iteratedFDeriv ℝ k (g t) y ∂μ := by
  induction k with
  | zero =>
    funext y
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E F').symm.toContinuousLinearEquiv.integral_comp_comm
      (fun t => g t y)).symm
  | succ k ih =>
    funext y
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih,
      (hasFDerivAt_integral_iter g hg hmeas b hb hbd k y).fderiv]
    have e := LinearIsometry.integral_comp_comm (μ := μ) (𝕜 := ℝ)
      (E := ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E) F')
      (F := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F')
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F').toLinearIsometry
      (fun t => iteratedFDeriv ℝ (k + 1) (g t) y)
    simp only [LinearIsometryEquiv.coe_toLinearIsometry] at e
    rw [e]
    simp
end GlobalTheory.ParamSchwartz
