-- Prove2me | Theorems.hex_33.hex_b3.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeSeptSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeSeptSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:04:02.234657+00:00
-- url     : https://prove2.me/theorems/33b3fdd4-e12e-49d1-a2ef-a1d2c219af25
-- title:
--   Zero bounded by sept remainder
-- statement:
--   Zero is bounded by any sept-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeSeptSubV2
    (l : WithTop NNReal) (s t u v w x y : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y := by sorry
