-- Prove2me | solution 1 for volume_image_ball_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:08.55267+00:00
-- url     : https://prove2.me/submissions/2fe17ea8-7a12-4bb5-a225-2afd6b2264ce

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) (hinj : InjOn G (ball 0 1))
    {b : ℝ} (hb : b ≤ 1) :
    volume (G '' ball 0 b) = ∫⁻ z in ball 0 b, ENNReal.ofReal (‖deriv G z‖ ^ 2) := by
  have hsub : ball (0 : ℂ) b ⊆ ball 0 1 := ball_subset_ball hb
  have hf' : ∀ z ∈ ball (0 : ℂ) b, HasFDerivWithinAt G
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv G z)).restrictScalars ℝ)
      (ball 0 b) z := fun z hz =>
    ((hG.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt.hasFDerivAt
      |>.restrictScalars ℝ).hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume measurableSet_ball hf' (hinj.mono hsub)]
  refine setLIntegral_congr_fun measurableSet_ball fun z _ => ?_
  congr 1
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars]
  simp [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
