-- Prove2me | Theorems.hex_0d.hex_f9.Thm_NRR_Geometry_continuous_planarPerimeter_scalePos_family
-- name    : NRR.Geometry.continuous_planarPerimeter_scalePos_family
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:31:48.545085+00:00
-- url     : https://prove2.me/theorems/0df958b3-7d9b-52bc-b6f2-b63b959a2349
-- title:
--   Geometry: continuous planar Perimeter scale Pos family
-- statement:
--   **Positive scaling corollary.** Scaling each body by a continuous positive factor preserves
--   perimeter continuity, using `planarPerimeter (rK) = r · planarPerimeter K`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterContinuity.lean#L105-L111
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterContinuity.lean#L105-L111

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
import Theorems.hex_e3.hex_e0.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_scalePos
import Theorems.hex_1e.hex_fc.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_scalePos

set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory _root_.NRR.Geometry.ConvexBody
variable {α : Type*} [TopologicalSpace α]

theorem NRR.Geometry.continuous_planarPerimeter_scalePos_family
    (K : α → ConvexBody Plane)
    (hK : Continuous fun a => planarPerimeter (K a))
    (r : α → ℝ) (hr : ∀ a, 0 < r a) (hrc : Continuous r) :
    Continuous fun a => planarPerimeter ((K a).scalePos (r a) (hr a)) := by sorry
