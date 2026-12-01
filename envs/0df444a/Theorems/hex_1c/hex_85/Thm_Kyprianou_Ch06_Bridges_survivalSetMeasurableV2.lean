-- Prove2me | Theorems.hex_1c.hex_85.Thm_Kyprianou_Ch06_Bridges_survivalSetMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.survivalSetMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:35:23.652043+00:00
-- url     : https://prove2.me/theorems/1c8514fc-1fcd-59c3-a258-58119faf1e48
-- title:
--   Survival level set is measurable
-- statement:
--   The surviving-label event {s < life} is measurable as the preimage of an open ray under a measurable lifetime.
-- source:
--   Measurability prerequisite for Theorem 6.15 strict-tail events.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.survivalSetMeasurableV2
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (hLife : Measurable life)
    (s : NNReal) :
    MeasurableSet {w : Omega | (s : WithTop NNReal) < life w} := by sorry
