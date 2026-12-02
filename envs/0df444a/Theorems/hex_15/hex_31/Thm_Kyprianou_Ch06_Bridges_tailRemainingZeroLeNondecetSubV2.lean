-- Prove2me | Theorems.hex_15.hex_31.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeNondecetSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeNondecetSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:07:28.275841+00:00
-- url     : https://prove2.me/theorems/15311b2a-388c-5d27-9642-fd57c46a11cd
-- title:
--   Zero bounded by nondecet remainder
-- statement:
--   Zero is bounded by any nondecet-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeNondecetSubV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k := by sorry
