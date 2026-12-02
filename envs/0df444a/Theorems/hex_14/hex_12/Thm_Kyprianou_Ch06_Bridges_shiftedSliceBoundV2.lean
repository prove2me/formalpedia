-- Prove2me | Theorems.hex_14.hex_12.Thm_Kyprianou_Ch06_Bridges_shiftedSliceBoundV2
-- name    : Kyprianou.Ch06.Bridges.shiftedSliceBoundV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:25:04.41664+00:00
-- url     : https://prove2.me/theorems/14126996-7239-514a-bef2-cf13a80f2e28
-- title:
--   Shifted middle-slice labels stay below shifted threshold
-- statement:
--   On the middle slice s<·≤t, shifted labels a-s stay below t-s and below t, the slice is measurable, and the shift map is measurable. Packages shifted-slice bounds for countable tail configurations in Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small shifted-bound step reusing LINKED slice cover, mono and shift bridges.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.shiftedSliceBoundV2
    (s t : NNReal) (hle : s ≤ t) :
    (∀ a : NNReal × ExcursionMarkV2,
      s < a.1 → a.1 ≤ t → a.1 - s ≤ t - s) ∧
      (∀ a : NNReal × ExcursionMarkV2,
        s < a.1 → a.1 ≤ t → a.1 - s ≤ t) ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∧
      Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2)) := by sorry
