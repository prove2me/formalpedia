-- Prove2me | Theorems.hex_1a.hex_d7.Thm_Kyprianou_Ch06_Bridges_tailRemainingMonoV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T23:11:41.76255+00:00
-- url     : https://prove2.me/theorems/1ad710e3-b2b9-567f-89c1-0a3d2d29c982
-- title:
--   Remaining lifetime is monotone in the cut level
-- statement:
--   If level t survives strictly before total local time l, then the remaining lifetime after t is at most the remaining lifetime after an earlier level s. Deterministic NNReal monotonicity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remaining-lifetime monotonicity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingMonoV2
    (l : WithTop NNReal) (s t : NNReal) :
    (t : WithTop NNReal) < l → s ≤ t → l.untopD 0 - t ≤ l.untopD 0 - s := by sorry
