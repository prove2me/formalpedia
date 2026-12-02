-- Prove2me | Theorems.hex_41.hex_77.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeSexdecetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeSexdecetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:58:08.487557+00:00
-- url     : https://prove2.me/theorems/41775666-4bb8-52c5-b0f4-eabb7018380b
-- title:
--   Zero bounded by sexdecet remainder
-- statement:
--   Zero is bounded by any sexdecet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeSexdecetSubV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h := by sorry
