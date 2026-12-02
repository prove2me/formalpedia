-- Prove2me | Theorems.hex_1f.hex_ed.Thm_Kyprianou_Ch06_Bridges_tailRemainingSeptdecetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingSeptdecetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:01:15.028159+00:00
-- url     : https://prove2.me/theorems/1fede7b0-1d08-5153-9e71-d6196140d45d
-- title:
--   Septdecet remainder plus zero is remainder
-- statement:
--   Adding zero after a septdecet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingSeptdecetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i := by sorry
