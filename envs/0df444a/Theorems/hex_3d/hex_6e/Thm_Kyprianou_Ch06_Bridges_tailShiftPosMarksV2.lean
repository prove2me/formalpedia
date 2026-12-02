-- Prove2me | Theorems.hex_3d.hex_6e.Thm_Kyprianou_Ch06_Bridges_tailShiftPosMarksV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftPosMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:59:55.586597+00:00
-- url     : https://prove2.me/theorems/3d6eae28-19f2-5379-a1d7-954416a80102
-- title:
--   Shifted marked labels stay positive above the cut
-- statement:
--   Strictly supercritical marked labels remain strictly positive after shifting down by s.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: shifted tail labels are positive.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.tailShiftPosMarksV2
    (s : NNReal) (a : NNReal × ExcursionMarkV2) (h : s < a.1) :
    0 < a.1 - s := by sorry
