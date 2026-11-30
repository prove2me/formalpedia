-- Prove2me | Theorems.hex_14.hex_56.Thm_NRR_Geometry_planarPerimeter_congr
-- name    : NRR.Geometry.planarPerimeter_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:17:05.240928+00:00
-- url     : https://prove2.me/theorems/1456d6a4-2769-5b60-ab24-af2f32ed5c4a
-- title:
--   Geometry: planar Perimeter congr
-- statement:
--   **Congruence.** The planar perimeter depends only on the underlying set of the convex body.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeter.lean#L85-L92
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeter.lean#L85-L92

import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody

theorem NRR.Geometry.planarPerimeter_congr
    {K L : ConvexBody Plane} (h : (K : Set Plane) = (L : Set Plane)) :
    planarPerimeter K = planarPerimeter L := by sorry
