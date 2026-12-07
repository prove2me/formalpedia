-- Prove2me | Theorems.hex_0b.hex_6d.Thm_Kyprianou_Ch10_Bridges_clean_prepassage_past_measurable
-- name    : Kyprianou.Ch10.Bridges.clean_prepassage_past_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:22:29.36354+00:00
-- url     : https://prove2.me/theorems/0b6d0deb-bde6-5c5a-bafe-dacd6e8a8013
-- title:
--   No strict negative value before observation belongs to the original history
-- statement:
--   A strict negative value before observation persists immediately to the right by right continuity, so a negative value can be detected at a rational history coordinate.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.Bridges.clean_prepassage_past_measurable {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (t : Time) :
    MeasurableSet[levyNaturalPast X t] {w | ∀ r : Time, r < t → 0 ≤ X.path r w} := by sorry
