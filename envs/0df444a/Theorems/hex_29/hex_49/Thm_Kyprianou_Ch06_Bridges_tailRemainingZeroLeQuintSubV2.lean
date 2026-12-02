-- Prove2me | Theorems.hex_29.hex_49.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeQuintSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeQuintSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:58:04.171301+00:00
-- url     : https://prove2.me/theorems/2949b64b-a847-52a7-828b-1e23f28cbe41
-- title:
--   Zero bounded by quint remainder
-- statement:
--   Zero is bounded by any quint-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeQuintSubV2
    (l : WithTop NNReal) (s t u v w : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w := by sorry
