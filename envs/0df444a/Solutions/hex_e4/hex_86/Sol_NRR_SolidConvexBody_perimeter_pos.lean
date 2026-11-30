-- Prove2me | solution 1 for NRR.SolidConvexBody.perimeter_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:20.787822+00:00
-- url     : https://prove2.me/submissions/14a83502-84dd-4b1b-834e-686fcf50c97e

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_b3.hex_49.Def_NRR_SupportFunction
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_31.hex_26.Def_NRR_Geometry_ConvexBody_PlanarPerimeterBasic
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
import Definitions.hex_e6.hex_2c.Def_NRR_AreaPerimeter
import Theorems.hex_81.hex_8a.Thm_NRR_Geometry_planarPerimeter_pos


set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.SolidConvexBody
namespace NRR.SolidConvexBody
theorem _root_.solution (K : SolidConvexBody) : 0 < K.toConvexBody.perimeter :=
  NRR.Geometry.planarPerimeter_pos K.toConvexBody
end NRR.SolidConvexBody
