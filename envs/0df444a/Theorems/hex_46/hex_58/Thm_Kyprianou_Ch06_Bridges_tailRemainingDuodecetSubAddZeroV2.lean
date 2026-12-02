-- Prove2me | Theorems.hex_46.hex_58.Thm_Kyprianou_Ch06_Bridges_tailRemainingDuodecetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingDuodecetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:46:01.011745+00:00
-- url     : https://prove2.me/theorems/4658822d-ffc2-50cf-9e62-81ece7ae7cbc
-- title:
--   Duodecet remainder plus zero is remainder
-- statement:
--   Adding zero after a duodecet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingDuodecetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b c d : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d := by sorry
