-- Prove2me | solution 1 for NRR.BodySpace.continuous_perimeter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:59:41.448637+00:00
-- url     : https://prove2.me/submissions/5c015aaa-b8a3-4d6b-9ba6-10119cfe3a48

import Mathlib
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Definitions.hex_e6.hex_2c.Def_NRR_AreaPerimeter
import Definitions.hex_ee.hex_83.Def_NRR_BodySpace_PerimeterContinuity
import Theorems.hex_1f.hex_b5.Thm_NRR_BodySpace_widthContinuousFamily
import Theorems.hex_40.hex_c2.Thm_NRR_ConvexSubbody_widthContinuousFamily
import Theorems.hex_97.hex_f3.Thm_NRR_Geometry_AngleWidthContinuousFamily_of_widthFamily
import Theorems.hex_38.hex_83.Thm_NRR_Geometry_ConvexBody_continuous_perimeter_of_angleWidth


set_option autoImplicit true
open Filter Topology
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR.BodySpace
theorem _root_.solution
    (hA : 0 < A) :
    Continuous fun C : BodySpace K A =>
      (C.toGeometryConvexBody hA).perimeter :=
  Geometry.ConvexBody.continuous_perimeter_of_angleWidth
    (fun C : BodySpace K A => C.toGeometryConvexBody hA)
    (Geometry.AngleWidthContinuousFamily.of_widthFamily
      (BodySpace.widthContinuousFamily hA))
end NRR.BodySpace
