-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.bddAbove_radSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:51:24.928053+00:00
-- url     : https://prove2.me/submissions/2d339fb3-f957-4cd0-9056-fa661c533eca

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Theorems.hex_60.hex_ab.Thm_NRR_Geometry_ConvexBody_isBounded
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
attribute [local simp] NRR.Geometry.norm_circleVec



set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (θ : ℝ) : BddAbove (radSet K θ) := by
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : Point2)
  refine ⟨R, fun t ht => ?_⟩
  have := hR ht.2
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_circleVec, mul_one,
    Real.norm_eq_abs, abs_of_nonneg ht.1] at this
  exact this
end HumanVerification.CauchyCrofton
