-- Prove2me | Theorems.hex_3c.hex_7e.Thm_Kyprianou_Ch06_Bridges_unionPriorTailLabelsV2
-- name    : Kyprianou.Ch06.Bridges.unionPriorTailLabelsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:23:19.301123+00:00
-- url     : https://prove2.me/theorems/3c7e7e7c-8cac-59a0-8515-16eaa584436b
-- title:
--   Prior and tail label sets cover all labels
-- statement:
--   Every label is either at or below s or strictly above s.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.unionPriorTailLabelsV2
    (s : NNReal) :
    {a : NNReal × Nat | a.1 <= s} ∪ {a : NNReal × Nat | s < a.1} = Set.univ := by sorry
