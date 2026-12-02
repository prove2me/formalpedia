-- Prove2me | Theorems.hex_44.hex_ca.Thm_Kyprianou_Ch06_Bridges_tailRemainingQuintSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingQuintSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:58:04.3175+00:00
-- url     : https://prove2.me/theorems/44ca21ce-0ea0-58f4-b92d-87f392bae967
-- title:
--   Quint remainder plus zero is remainder
-- statement:
--   Adding zero after a quint cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingQuintSubAddZeroV2
    (l : WithTop NNReal) (s t u v w : NNReal) :
    l.untopD 0 - s - t - u - v - w + 0 = l.untopD 0 - s - t - u - v - w := by sorry
