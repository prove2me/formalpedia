-- Prove2me | Theorems.hex_3b.hex_50.Thm_NRR_ConvexSubbody_embedding_toNonemptyCompacts
-- name    : NRR.ConvexSubbody.embedding_toNonemptyCompacts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:22:42.259664+00:00
-- url     : https://prove2.me/theorems/3b5052fe-b7f4-4e9a-bf19-3f22af5714c0
-- title:
--   Convex Subbody: embedding to Nonempty Compacts
-- statement:
--   The Convex Subbody construction uses the embedding to Nonempty Compacts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L71-L73
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L71-L73

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.embedding_toNonemptyCompacts :
    IsEmbedding (ConvexSubbody.toNonemptyCompacts (K := K)) := by sorry
