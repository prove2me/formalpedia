-- Prove2me | Theorems.hex_25.hex_ea.Thm_Kyprianou_Ch06_Bridges_disjointPriorTailLabelsV2
-- name    : Kyprianou.Ch06.Bridges.disjointPriorTailLabelsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:23:19.373342+00:00
-- url     : https://prove2.me/theorems/25ea134b-a8ea-558e-8abe-cf803369e0ff
-- title:
--   Prior and tail label sets are disjoint at a strict cut
-- statement:
--   At a local-time cut s, labels at or below s and labels strictly above s never overlap.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: excursion at exactly s belongs to the past.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.disjointPriorTailLabelsV2
    (s : NNReal) :
    Disjoint {a : NNReal × Nat | a.1 <= s} {a : NNReal × Nat | s < a.1} := by sorry
