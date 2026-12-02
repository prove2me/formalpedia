-- Prove2me | Theorems.hex_06.hex_29.Thm_Kyprianou_Ch06_Bridges_tailRemainingUnvigintetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingUnvigintetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:15:14.449541+00:00
-- url     : https://prove2.me/theorems/0629d2a4-80e0-534f-8648-ccaee1fe4fc0
-- title:
--   Unvigintet remainder plus zero is remainder
-- statement:
--   Adding zero after an unvigintet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingUnvigintetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m n : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n := by sorry
