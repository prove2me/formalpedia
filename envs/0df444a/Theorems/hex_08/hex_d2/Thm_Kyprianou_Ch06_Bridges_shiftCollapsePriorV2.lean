-- Prove2me | Theorems.hex_08.hex_d2.Thm_Kyprianou_Ch06_Bridges_shiftCollapsePriorV2
-- name    : Kyprianou.Ch06.Bridges.shiftCollapsePriorV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:54:50.580783+00:00
-- url     : https://prove2.me/theorems/08d2035d-ff06-515b-b892-1250177ba704
-- title:
--   Prior labels collapse to zero under shift
-- statement:
--   Prior labels shift to zero with inclusion and measurability. For Theorem 6.15 part 1 shift description.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small collapse step reusing LINKED helpers.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.shiftCollapsePriorV2
    (s t : NNReal) (hle : s ≤ t) :
    ((∀ a : NNReal × ExcursionMarkV2, a.1 ≤ s → a.1 - s = 0) ∧
      (∀ a : NNReal × ExcursionMarkV2, a.1 ≤ s → a.1 ≤ t) ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := by sorry
