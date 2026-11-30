-- Prove2me | Theorems.hex_11.hex_36.Thm_NRR_ConvexSubbody_toNonemptyCompacts_carrier
-- name    : NRR.ConvexSubbody.toNonemptyCompacts_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:06:07.598232+00:00
-- url     : https://prove2.me/theorems/1136e8eb-fda6-4e8a-923b-81a20ddaa46f
-- title:
--   Convex Subbody: to Nonempty Compacts carrier
-- statement:
--   The Convex Subbody construction uses the to Nonempty Compacts carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L47-L49
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L47-L49

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.toNonemptyCompacts_carrier (C : ConvexSubbody K) :
    (C.toNonemptyCompacts : Set Plane) = (C.body : Set Plane) := by sorry

attribute [defeq] NRR.ConvexSubbody.toNonemptyCompacts_carrier
