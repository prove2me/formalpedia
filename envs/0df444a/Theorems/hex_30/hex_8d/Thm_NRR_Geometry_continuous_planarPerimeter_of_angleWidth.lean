-- Prove2me | Theorems.hex_30.hex_8d.Thm_NRR_Geometry_continuous_planarPerimeter_of_angleWidth
-- name    : NRR.Geometry.continuous_planarPerimeter_of_angleWidth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:29:27.90605+00:00
-- url     : https://prove2.me/theorems/308d3b43-23e9-4e1d-bc09-2546df6c5f66
-- title:
--   Geometry: continuous planar Perimeter of angle Width
-- statement:
--   **Main theorem.** If a family of convex bodies has a continuous angle-width integrand, then
--   its planar (Cauchy) perimeter is continuous in the parameter. This holds for an arbitrary
--   topological parameter space `α`; no metric/first-countability assumption is needed.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterContinuity.lean#L85-L92
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterContinuity.lean#L85-L92

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory _root_.NRR.Geometry.ConvexBody
variable {α : Type*} [TopologicalSpace α]

theorem NRR.Geometry.continuous_planarPerimeter_of_angleWidth
    (K : α → ConvexBody Plane) (hK : AngleWidthContinuousFamily K) :
    Continuous fun a : α => planarPerimeter (K a) := by sorry
