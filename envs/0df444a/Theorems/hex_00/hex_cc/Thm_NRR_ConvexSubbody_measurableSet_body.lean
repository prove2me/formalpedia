-- Prove2me | Theorems.hex_00.hex_cc.Thm_NRR_ConvexSubbody_measurableSet_body
-- name    : NRR.ConvexSubbody.measurableSet_body
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:25:49.711812+00:00
-- url     : https://prove2.me/theorems/00ccf768-3707-5fe6-8154-b2493edb246f
-- title:
--   Convex Subbody: measurable Set body
-- statement:
--   The carrier of a subbody is measurable (it is compact, hence closed).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean#L32-L34
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean#L32-L34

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

theorem NRR.ConvexSubbody.measurableSet_body (C : ConvexSubbody K) :
    MeasurableSet (C.body : Set Plane) := by sorry
