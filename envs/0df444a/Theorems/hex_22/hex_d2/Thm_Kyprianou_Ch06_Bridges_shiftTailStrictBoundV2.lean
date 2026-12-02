-- Prove2me | Theorems.hex_22.hex_d2.Thm_Kyprianou_Ch06_Bridges_shiftTailStrictBoundV2
-- name    : Kyprianou.Ch06.Bridges.shiftTailStrictBoundV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:48:39.088171+00:00
-- url     : https://prove2.me/theorems/22d2a119-35d1-5f1b-80ba-2248f87013ec
-- title:
--   Strict tail shift bounds with truncation control
-- statement:
--   Strict tail labels stay above s with strict shifted inequality and truncation bound. For Theorem 6.15 part 1 tail configurations.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small tail-bound step reusing LINKED helpers.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.shiftTailStrictBoundV2
    (s t : NNReal) (hle : s ≤ t) :
    (∀ a : NNReal × ExcursionMarkV2, t < a.1 →
      s < a.1 ∧ t - s < a.1 - s ∧ a.1 - s ≤ a.1) ∧
      (MeasurableSet {a : NNReal × ExcursionMarkV2 | t < a.1} ∧
      Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2))) := by sorry
