-- Prove2me | Theorems.hex_2e.hex_5c.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeDoubleSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeDoubleSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:47:35.434296+00:00
-- url     : https://prove2.me/theorems/2e5c62de-e76b-5193-9a45-369dfce71fc2
-- title:
--   Zero bounded by double remainder
-- statement:
--   Zero is bounded by any double-cut surviving remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeDoubleSubV2
    (l : WithTop NNReal) (s t : NNReal) :
    0 ≤ l.untopD 0 - s - t := by sorry
