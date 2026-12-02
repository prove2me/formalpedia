-- Prove2me | Theorems.hex_0f.hex_9c.Thm_Kyprianou_Ch06_Bridges_middleUnionTailEqV2
-- name    : Kyprianou.Ch06.Bridges.middleUnionTailEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:45:10.863857+00:00
-- url     : https://prove2.me/theorems/0f9c2ec9-8af6-5f2b-a20a-edfd30f05d6c
-- title:
--   Middle plus tail equals strict tail
-- statement:
--   Middle slice plus strict tail equals strict tail from s, with measurability. For Theorem 6.15 part 1 tail splitting.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small union step reusing LINKED helpers.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.middleUnionTailEqV2
    (s t : NNReal) (hle : s ≤ t) :
    (({a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∪
      {a : NNReal × ExcursionMarkV2 | t < a.1} =
      {a : NNReal × ExcursionMarkV2 | s < a.1}) ∧
      (MeasurableSet ({a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∪
        {a : NNReal × ExcursionMarkV2 | t < a.1}) ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1})) := by sorry
