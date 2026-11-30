-- Prove2me | Theorems.hex_36.hex_35.Thm_Kyprianou_Ch06_Bridges_leftInverseClockTranslationAtAttainedLevelV2
-- name    : Kyprianou.Ch06.Bridges.leftInverseClockTranslationAtAttainedLevelV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:15:00.087709+00:00
-- url     : https://prove2.me/theorems/3635de78-f183-5406-8994-a443a6e262aa
-- title:
--   Translation of left inverse clock at an attained level
-- statement:
--   Shifting a monotone local-time clock at a chronological epoch where its value is s translates the left inverse at every later label s+u, u positive, by that chronological epoch.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib
import Theorems.hex_b7.hex_5f.Thm_Kyprianou_Ch06_Bridges_inverseClockTranslationAtAttainedLevelV2
open Set Filter Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.leftInverseClockTranslationAtAttainedLevelV2 {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (T s u : NNReal) (hm : Monotone (fun t => L t w))
    (hT : L T w = s) (hu : 0 < u) :
    excursionInverseClockLeftV2 L (s+u) w =
      (T : WithTop NNReal) + excursionInverseClockLeftV2
        (fun t z => L (T+t) z - L T z) u w := by
  sorry
