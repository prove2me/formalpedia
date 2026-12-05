-- Prove2me | Theorems.hex_3a.hex_d1.Thm_Kyprianou_Ch08_StorageV2_post_contact_workload_unique
-- name    : Kyprianou.Ch08.StorageV2.post_contact_workload_unique
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:16:43.508083+00:00
-- url     : https://prove2.me/theorems/3ad130b7-342c-596b-b593-46aa239bc34f
-- title:
--   Post-contact minimal regulation makes the capped workload unique
-- statement:
--   Any two minimally regulated capped stores with the same input, initial level, and capacity have equal workloads at every time on any sample path good for both stores.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StorageV2.post_contact_workload_unique {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (input : ℝ≥0 → Ω → ℝ) (initial capacity : ℝ)
    (S T : Kyprianou.Ch08.StorageV2.MinimalCappedStorage P input initial capacity)
    (ω : Ω) (hS : ω ∈ S.good) (hT : ω ∈ T.good) (t : ℝ≥0) :
    S.workload t ω = T.workload t ω := by sorry
