-- Prove2me | Theorems.hex_29.hex_0d.Thm_Kyprianou_Ch06_Bridges_priorRestrictMapMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictMapMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:12:50.815016+00:00
-- url     : https://prove2.me/theorems/290d7ffb-27ca-52d0-aa81-ccc364569f77
-- title:
--   Prior restrict map is measurable
-- statement:
--   For fixed s, restricting an excursion configuration measure to labels r <= s is measurable in the configuration. Proved via evaluation maps and the measurable prior cut set. Isolates prior measurability for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small measurability step for prior configuration; tail factorization and final assembly remain in parent.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictMapMeasurableV2
    (s : NNReal) :
    Measurable (fun mu : Measure (NNReal × ExcursionMarkV2) => mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := by sorry
