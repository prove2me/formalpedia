-- Prove2me | Theorems.hex_1a.hex_8a.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeSexvigintetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeSexvigintetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:31:09.471748+00:00
-- url     : https://prove2.me/theorems/1a8a022c-a7c9-4b77-8f37-4ca75d3228bc
-- title:
--   Zero bounded by sexvigintet remainder
-- statement:
--   Zero is bounded by any sexvigintet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeSexvigintetSubV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m n o p q r s1 : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p - q - r - s1 := by sorry
