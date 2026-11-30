-- Prove2me | Theorems.hex_26.hex_fa.Thm_NRR_ConvexSubbody_isometry_toNonemptyCompacts
-- name    : NRR.ConvexSubbody.isometry_toNonemptyCompacts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:07:14.423572+00:00
-- url     : https://prove2.me/theorems/26fa74c0-b756-5a5e-954b-da3faf1b1848
-- title:
--   Convex Subbody: isometry to Nonempty Compacts
-- statement:
--   The forgetful map to `NonemptyCompacts` is an **isometry**: both sides measure the Hausdorff
--   extended distance between the same carriers.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L53-L58
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L53-L58

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.isometry_toNonemptyCompacts :
    Isometry (ConvexSubbody.toNonemptyCompacts (K := K)) := by sorry
