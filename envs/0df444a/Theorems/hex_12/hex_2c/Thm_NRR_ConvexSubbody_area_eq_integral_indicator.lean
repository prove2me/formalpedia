-- Prove2me | Theorems.hex_12.hex_2c.Thm_NRR_ConvexSubbody_area_eq_integral_indicator
-- name    : NRR.ConvexSubbody.area_eq_integral_indicator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:31:59.683984+00:00
-- url     : https://prove2.me/theorems/122ca0e4-c053-4c14-be1e-d3089bb5154d
-- title:
--   Convex Subbody: area eq integral indicator
-- statement:
--   **Area as an indicator integral.** The area of a subbody equals the Lebesgue integral of the
--   `0/1` indicator of its carrier.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean#L38-L41
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean#L38-L41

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

theorem NRR.ConvexSubbody.area_eq_integral_indicator (C : ConvexSubbody K) :
    C.area = ∫ x, (C.body : Set Plane).indicator (fun _ => (1 : ℝ)) x ∂volume := by sorry
