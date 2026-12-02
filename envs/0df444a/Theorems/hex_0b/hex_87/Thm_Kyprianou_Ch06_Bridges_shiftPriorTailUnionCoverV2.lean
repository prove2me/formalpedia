-- Prove2me | Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
-- name    : Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:08:03.786936+00:00
-- url     : https://prove2.me/theorems/0b878890-ac8e-5f94-b5e4-6de901f76fa8
-- title:
--   Prior and strict tail cover all labels
-- statement:
--   Prior labels up to s and strict tail labels above s cover every label with measurable witnesses. For Theorem 6.15 part 1 partition.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small cover step reusing LINKED threshold helpers.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2
    (s : NNReal) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ) ∧
      (MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧ MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1}) := by sorry
