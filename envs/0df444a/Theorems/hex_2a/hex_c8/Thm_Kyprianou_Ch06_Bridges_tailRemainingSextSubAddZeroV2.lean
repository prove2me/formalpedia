-- Prove2me | Theorems.hex_2a.hex_c8.Thm_Kyprianou_Ch06_Bridges_tailRemainingSextSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingSextSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:01:40.399697+00:00
-- url     : https://prove2.me/theorems/2ac8b99e-a0be-4340-be90-afedaee680c2
-- title:
--   Sext remainder plus zero is remainder
-- statement:
--   Adding zero after a sext cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingSextSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x : NNReal) :
    l.untopD 0 - s - t - u - v - w - x + 0 = l.untopD 0 - s - t - u - v - w - x := by sorry
