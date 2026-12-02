-- Prove2me | Theorems.hex_13.hex_46.Thm_Kyprianou_Ch06_Bridges_middleSliceDisjointV2
-- name    : Kyprianou.Ch06.Bridges.middleSliceDisjointV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:22:56.467294+00:00
-- url     : https://prove2.me/theorems/1346983b-1150-5742-a9d0-685d7bba72d5
-- title:
--   Prior/middle/tail pairwise disjointness at ordered cuts
-- statement:
--   At ordered cuts s ≤ t, prior/middle, middle/tail and triple intersections are empty. Packages disjointness for additivity of restrict measures in Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small disjointness step toward countable tail configurations, reusing LINKED mono-sets and shift bridges.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.middleSliceDisjointV2
    (s t : NNReal) (hle : s ≤ t) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} = ∅) ∧
      (({a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∩
        {a : NNReal × ExcursionMarkV2 | t < a.1} = ∅) ∧
      ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩
        {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∩
        {a : NNReal × ExcursionMarkV2 | t < a.1} = ∅)) := by sorry
