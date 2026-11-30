-- Prove2me | Theorems.hex_0c.hex_32.Thm_NRR_Geometry_planarPerimeter_nonneg
-- name    : NRR.Geometry.planarPerimeter_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:14:56.175052+00:00
-- url     : https://prove2.me/theorems/0c3251d5-5788-41dc-aea6-bf2720cc8c48
-- title:
--   Geometry: planar Perimeter nonneg
-- statement:
--   The planar perimeter is nonnegative.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeter.lean#L73-L82
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeter.lean#L73-L82

import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody

theorem NRR.Geometry.planarPerimeter_nonneg
    (K : ConvexBody Plane) :
    0 ≤ planarPerimeter K := by sorry
