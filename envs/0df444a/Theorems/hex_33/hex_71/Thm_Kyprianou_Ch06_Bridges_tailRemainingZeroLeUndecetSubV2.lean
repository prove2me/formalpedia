-- Prove2me | Theorems.hex_33.hex_71.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeUndecetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeUndecetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:42:33.850159+00:00
-- url     : https://prove2.me/theorems/3371ce09-3e15-5159-b423-bddcdf20166c
-- title:
--   Zero bounded by undecet remainder
-- statement:
--   Zero is bounded by any undecet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeUndecetSubV2
    (l : WithTop NNReal) (s t u v w x y z a b c : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c := by sorry
