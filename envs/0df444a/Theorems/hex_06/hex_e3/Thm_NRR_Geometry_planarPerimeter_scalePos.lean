-- Prove2me | Theorems.hex_06.hex_e3.Thm_NRR_Geometry_planarPerimeter_scalePos
-- name    : NRR.Geometry.planarPerimeter_scalePos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:03:04.984497+00:00
-- url     : https://prove2.me/theorems/06e39fac-9406-575f-b035-3b49c253a8a7
-- title:
--   Geometry: planar Perimeter scale Pos
-- statement:
--   **Positive scaling** of the planar perimeter: `perimeter (rK) = r · perimeter K`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterTransform.lean#L65-L73
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterTransform.lean#L65-L73

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody

theorem NRR.Geometry.planarPerimeter_scalePos
    (K : ConvexBody Plane) {r : ℝ} (hr : 0 < r) :
    planarPerimeter (K.scalePos r hr) = r * planarPerimeter K := by sorry
