-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.isClosed_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:11:13.979116+00:00
-- url     : https://prove2.me/submissions/3e710674-b782-4a0a-9229-df08bc947a1c

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed


set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (j : ℤ) : IsClosed (edge K A j) := by
  rw [edge, segment_eq_image']
  exact ((isCompact_Icc (a := (0:ℝ)) (b := 1)).image (by fun_prop)).isClosed
end HumanVerification.CauchyCrofton
