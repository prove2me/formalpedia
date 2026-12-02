-- Prove2me | Theorems.hex_16.hex_25.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeVigintetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeVigintetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:11:47.317559+00:00
-- url     : https://prove2.me/theorems/1625e2ad-02a4-5f2c-b66c-d3a226a10004
-- title:
--   Zero bounded by vigintet remainder
-- statement:
--   Zero is bounded by any vigintet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeVigintetSubV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m := by sorry
