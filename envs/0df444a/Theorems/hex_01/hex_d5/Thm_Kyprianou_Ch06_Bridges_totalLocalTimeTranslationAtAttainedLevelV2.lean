-- Prove2me | Theorems.hex_01.hex_d5.Thm_Kyprianou_Ch06_Bridges_totalLocalTimeTranslationAtAttainedLevelV2
-- name    : Kyprianou.Ch06.Bridges.totalLocalTimeTranslationAtAttainedLevelV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:27:51.921322+00:00
-- url     : https://prove2.me/theorems/01d5f599-f875-543e-add3-31c30faed072
-- title:
--   Extended total local time translation at an attained level
-- statement:
--   The total local time equals the attained level plus the total local time of the restarted clock, retaining infinity.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.totalLocalTimeTranslationAtAttainedLevelV2 {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (T s : NNReal) (hm : Monotone (fun t => L t w))
    (hT : L T w = s) :
    totalLocalTimeV2 L w =
      (s:WithTop NNReal) + totalLocalTimeV2 (fun t z => L (T+t) z-L T z) w := by
  sorry
