-- Prove2me | solution 1 for continuousOn_holA_integrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:38.403911+00:00
-- url     : https://prove2.me/submissions/c7d0cfc0-4098-4336-a3dc-b906b4180de2

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_8d.hex_0f.Thm_continuousOn_holW
public import Theorems.hex_a4.hex_f1.Thm_continuous_jac

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (fun θ => ((jac G r θ : ℝ) : ℂ) • (star (holW G k r θ) * projE0 * holW G k r θ))
      (Icc 0 (2 * π)) := by
  have hW := continuousOn_holW k hG hr
  have hstar : Continuous (fun T : L2N →L[ℂ] L2N => star T) := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using
      (LinearIsometryEquiv.continuous
        (ContinuousLinearMap.adjoint : (L2N →L[ℂ] L2N) ≃ₗᵢ⋆[ℂ] (L2N →L[ℂ] L2N)))
  refine (continuous_ofReal.comp (continuous_jac hG hr)).continuousOn.smul ?_
  exact ((hstar.comp_continuousOn hW).mul continuousOn_const).mul hW
