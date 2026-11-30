-- Prove2me | Theorems.hex_38.hex_83.Thm_NRR_Geometry_ConvexBody_continuous_perimeter_of_angleWidth
-- name    : NRR.Geometry.ConvexBody.continuous_perimeter_of_angleWidth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:29:10.918345+00:00
-- url     : https://prove2.me/theorems/38833ded-9720-5f49-9fec-de0c6f1413a0
-- title:
--   Convex Body: continuous perimeter of angle Width
-- statement:
--   **Continuity of perimeter** for a family of convex bodies whose angle-width integrand is
--   jointly continuous. There is no metric topology on `Geometry.ConvexBody`; continuity is therefore stated for an
--   explicit family with a jointly continuous angle-width integrand.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/AreaPerimeter.lean#L53-L58
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/AreaPerimeter.lean#L53-L58

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_b3.hex_49.Def_NRR_SupportFunction
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_31.hex_26.Def_NRR_Geometry_ConvexBody_PlanarPerimeterBasic
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
import Definitions.hex_e6.hex_2c.Def_NRR_AreaPerimeter
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.continuous_perimeter_of_angleWidth
    {α : Type*} [TopologicalSpace α]
    (K : α → ConvexBody Plane)
    (hK : Geometry.AngleWidthContinuousFamily K) :
    Continuous fun a => (K a).perimeter := by sorry
