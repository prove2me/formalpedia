-- Prove2me | Theorems.hex_11.hex_08.Thm_Kyprianou_Ch06_Bridges_tailTopRemainingEqZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailTopRemainingEqZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:15:04.877847+00:00
-- url     : https://prove2.me/theorems/110841eb-45d3-579a-adb0-ea167cab7690
-- title:
--   Infinite lifetime leaves zero finite remainder
-- statement:
--   The finite part of infinite total local time is zero, so the translated remainder after any cut is zero. Deterministic WithTop fact used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic infinite-lifetime remainder for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailTopRemainingEqZeroV2
    (s : NNReal) :
    (⊤ : WithTop NNReal).untopD 0 - s = 0 := by sorry
