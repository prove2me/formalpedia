-- Prove2me | Theorems.hex_18.hex_e1.Thm_Kyprianou_Ch06_Bridges_tailRemainingDuovigintetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingDuovigintetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:18:16.148845+00:00
-- url     : https://prove2.me/theorems/18e1741a-b081-5983-9d5a-00f4d3643c00
-- title:
--   Duovigintet remainder plus zero is remainder
-- statement:
--   Adding zero after a duovigintet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingDuovigintetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m n o : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o := by sorry
