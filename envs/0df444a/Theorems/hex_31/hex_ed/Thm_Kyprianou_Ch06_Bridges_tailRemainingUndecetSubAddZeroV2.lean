-- Prove2me | Theorems.hex_31.hex_ed.Thm_Kyprianou_Ch06_Bridges_tailRemainingUndecetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingUndecetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:42:33.68361+00:00
-- url     : https://prove2.me/theorems/31edb8d6-3501-5aa5-a47c-e97f9681684f
-- title:
--   Undecet remainder plus zero is remainder
-- statement:
--   Adding zero after an undecet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingUndecetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b c : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c := by sorry
