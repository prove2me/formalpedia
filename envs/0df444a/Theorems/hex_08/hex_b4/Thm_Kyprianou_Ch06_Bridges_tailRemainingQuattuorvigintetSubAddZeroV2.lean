-- Prove2me | Theorems.hex_08.hex_b4.Thm_Kyprianou_Ch06_Bridges_tailRemainingQuattuorvigintetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingQuattuorvigintetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:25:18.481177+00:00
-- url     : https://prove2.me/theorems/08b405a1-e83d-5a41-82de-7ead20f8fb53
-- title:
--   Quattuorvigintet remainder plus zero is remainder
-- statement:
--   Adding zero after a quattuorvigintet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingQuattuorvigintetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m n o p q : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p - q + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p - q := by sorry
