-- Prove2me | Theorems.hex_35.hex_c8.Thm_NRR_Geometry_intervalIntegrable_comp_circleVec
-- name    : NRR.Geometry.intervalIntegrable_comp_circleVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:13:00.115049+00:00
-- url     : https://prove2.me/theorems/35c8ad4b-5e57-52b5-b448-fda499cfeffc
-- title:
--   Geometry: interval Integrable comp circle Vec
-- statement:
--   Any continuous scalar field on the plane, composed with `circleVec`, is interval-integrable
--   on `[0, 2π]`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L98-L102
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L98-L102

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory

theorem NRR.Geometry.intervalIntegrable_comp_circleVec
    {f : Plane → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun θ : ℝ => f (circleVec θ))
      volume 0 (2 * Real.pi) := by sorry
