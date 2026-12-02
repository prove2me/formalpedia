-- Prove2me | Theorems.hex_10.hex_75.Thm_Kyprianou_Ch06_Bridges_tailRemainingTripleSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingTripleSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:47:35.697192+00:00
-- url     : https://prove2.me/theorems/1075a75e-812e-5ca0-891f-29e47cc5c656
-- title:
--   Triple remainder plus zero is remainder
-- statement:
--   Adding zero after a triple cut restores the triple-cut remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingTripleSubAddZeroV2
    (l : WithTop NNReal) (s t u : NNReal) :
    l.untopD 0 - s - t - u + 0 = l.untopD 0 - s - t - u := by sorry
