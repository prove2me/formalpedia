-- Prove2me | Theorems.hex_29.hex_8d.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroAddDoubleSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroAddDoubleSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:44:45.550078+00:00
-- url     : https://prove2.me/theorems/298d8cac-90b9-5098-8ee2-f53b8388fd8a
-- title:
--   Zero plus double remainder is remainder
-- statement:
--   Adding zero to the double-cut surviving remainder leaves it unchanged. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroAddDoubleSubV2
    (l : WithTop NNReal) (s t : NNReal) :
    0 + (l.untopD 0 - s - t) = l.untopD 0 - s - t := by sorry
