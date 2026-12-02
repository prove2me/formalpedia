-- Prove2me | Theorems.hex_30.hex_8c.Thm_Kyprianou_Ch06_Bridges_tailPriorInterEmptyV2
-- name    : Kyprianou.Ch06.Bridges.tailPriorInterEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:42:36.714376+00:00
-- url     : https://prove2.me/theorems/308cd4a8-b8d6-5810-a999-efe8dba266b5
-- title:
--   Tail-first intersection is empty
-- statement:
--   Strict tail meet prior labels is empty, tail-first form for Theorem 6.15 part 1 separation.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Tail-first intersection from LINKED partition.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailPriorInterEmptyV2
    (s : NNReal) :
    ({a : NNReal × ExcursionMarkV2 | s < a.1} ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = ∅) := by sorry
