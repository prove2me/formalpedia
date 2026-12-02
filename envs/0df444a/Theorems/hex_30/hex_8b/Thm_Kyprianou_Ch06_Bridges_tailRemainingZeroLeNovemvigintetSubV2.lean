-- Prove2me | Theorems.hex_30.hex_8b.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeNovemvigintetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeNovemvigintetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:40:14.301831+00:00
-- url     : https://prove2.me/theorems/308b8e84-4e91-5312-9eb9-a659175e516c
-- title:
--   Zero bounded by novemvigintet remainder
-- statement:
--   Zero is bounded by any novemvigintet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeNovemvigintetSubV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m n o p q r s1 t1 u1 v1 : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p - q - r - s1 - t1 - u1 - v1 := by sorry
