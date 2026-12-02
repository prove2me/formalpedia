-- Prove2me | Theorems.hex_05.hex_a9.Thm_Kyprianou_Ch06_Bridges_tailRemainingSubMonoOfLeV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingSubMonoOfLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:27:59.073312+00:00
-- url     : https://prove2.me/theorems/05a97e21-e125-551c-9c09-7357428f0cff
-- title:
--   Larger cut leaves smaller remainder
-- statement:
--   A larger second cut leaves a smaller double remainder. Deterministic NNReal monotonicity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder monotonicity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingSubMonoOfLeV2
    (l : WithTop NNReal) (s t u : NNReal) (h : t ≤ u) :
    l.untopD 0 - s - u ≤ l.untopD 0 - s - t := by sorry
