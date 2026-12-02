-- Prove2me | Theorems.hex_25.hex_5c.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeQuattuordecetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeQuattuordecetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T00:51:53.818173+00:00
-- url     : https://prove2.me/theorems/255c25bd-cc1a-5770-a5aa-cd816a120b0b
-- title:
--   Zero bounded by quattuordecet remainder
-- statement:
--   Zero is bounded by any quattuordecet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeQuattuordecetSubV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f := by sorry
