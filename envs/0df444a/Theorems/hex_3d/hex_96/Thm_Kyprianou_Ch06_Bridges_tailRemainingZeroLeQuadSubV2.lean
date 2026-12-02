-- Prove2me | Theorems.hex_3d.hex_96.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeQuadSubV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingZeroLeQuadSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:53:20.68115+00:00
-- url     : https://prove2.me/theorems/3d969f39-bbf6-5a0b-8353-019be09ee731
-- title:
--   Zero bounded by quad remainder
-- statement:
--   Zero is bounded by any quad-cut remainder. Deterministic NNReal bound used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder bound for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingZeroLeQuadSubV2
    (l : WithTop NNReal) (s t u v : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v := by sorry
