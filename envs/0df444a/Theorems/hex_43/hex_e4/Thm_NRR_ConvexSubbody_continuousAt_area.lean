-- Prove2me | Theorems.hex_43.hex_e4.Thm_NRR_ConvexSubbody_continuousAt_area
-- name    : NRR.ConvexSubbody.continuousAt_area
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:26:21.724552+00:00
-- url     : https://prove2.me/theorems/43e44190-7c5a-548d-9d89-5735eea0af8b
-- title:
--   Convex Subbody: continuous At area
-- statement:
--   **Continuity at a point** of the area functional, via dominated convergence with the parent
--   indicator as dominating function.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean#L87-L98
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean#L87-L98

import Mathlib
import Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
set_option autoImplicit true
open MeasureTheory
open Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.continuousAt_area (C₀ : ConvexSubbody K) :
    ContinuousAt (fun C : ConvexSubbody K => C.area) C₀ := by sorry
