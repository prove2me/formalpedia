-- Prove2me | Theorems.hex_1d.hex_17.Thm_NRR_Geometry_circleVec_periodic
-- name    : NRR.Geometry.circleVec_periodic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:49.330682+00:00
-- url     : https://prove2.me/theorems/1d177ef6-c55b-5249-9dfe-c1ae9f8c1639
-- title:
--   Geometry: circle Vec periodic
-- statement:
--   The angle parameterization is `2π`-periodic.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L85-L88
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L85-L88

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory

theorem NRR.Geometry.circleVec_periodic : Function.Periodic circleVec (2 * Real.pi) := by sorry
