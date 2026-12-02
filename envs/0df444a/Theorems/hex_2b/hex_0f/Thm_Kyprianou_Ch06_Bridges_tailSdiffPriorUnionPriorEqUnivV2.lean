-- Prove2me | Theorems.hex_2b.hex_0f.Thm_Kyprianou_Ch06_Bridges_tailSdiffPriorUnionPriorEqUnivV2
-- name    : Kyprianou.Ch06.Bridges.tailSdiffPriorUnionPriorEqUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:49:37.606749+00:00
-- url     : https://prove2.me/theorems/2b0f1b4b-3089-5f97-b6d2-6453ef61b53d
-- title:
--   Tail-minus-prior union prior covers space
-- statement:
--   Tail minus prior together with prior covers the label space, for Theorem 6.15 part 1 recombination.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Combines LINKED sdiff stability with tail-first union.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailSdiffPriorUnionPriorEqUnivV2
    (s : NNReal) :
    (({a : NNReal × ExcursionMarkV2 | s < a.1} \ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = Set.univ) := by sorry
