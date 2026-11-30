-- Prove2me | Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
-- name    : NRR.Geometry.norm_circleVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:23.039178+00:00
-- url     : https://prove2.me/theorems/3a415eaf-ff05-5b3b-9c57-dfa073ff3adb
-- title:
--   Geometry: norm circle Vec
-- statement:
--   `circleVec θ` is a unit vector: `‖circleVec θ‖ = 1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L59-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L59-L65

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory

theorem NRR.Geometry.norm_circleVec (θ : ℝ) :
    ‖circleVec θ‖ = 1 := by sorry
