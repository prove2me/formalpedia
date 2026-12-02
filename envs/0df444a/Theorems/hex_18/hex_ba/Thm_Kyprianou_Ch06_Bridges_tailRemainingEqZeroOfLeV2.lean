-- Prove2me | Theorems.hex_18.hex_ba.Thm_Kyprianou_Ch06_Bridges_tailRemainingEqZeroOfLeV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingEqZeroOfLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:15:04.793774+00:00
-- url     : https://prove2.me/theorems/18ba007b-d806-5262-a31b-0c7794c883cc
-- title:
--   Remaining lifetime vanishes when the cut exceeds the total
-- statement:
--   If the cut level exceeds the total local-time lifetime, the translated remaining lifetime is zero. Deterministic NNReal truncation used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remaining-lifetime zero case for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingEqZeroOfLeV2
    (l : WithTop NNReal) (s : NNReal) :
    l.untopD 0 ≤ s → l.untopD 0 - s = 0 := by sorry
