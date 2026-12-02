-- Prove2me | Theorems.hex_10.hex_71.Thm_Kyprianou_Ch06_Bridges_priorTailRestrictAddV2
-- name    : Kyprianou.Ch06.Bridges.priorTailRestrictAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:25:04.392766+00:00
-- url     : https://prove2.me/theorems/1071a831-fb4b-5dba-8dd4-19ff6001f50c
-- title:
--   Prior and tail restrictions add back to the full configuration
-- statement:
--   Restricting a label configuration to at-or-below s and to strictly above s adds back to the whole.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18; builds on disjointPriorTailLabelsV2 and unionPriorTailLabelsV2.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open Set MeasureTheory
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.priorTailRestrictAddV2
    (mu : Measure (NNReal × Nat)) (s : NNReal)
    (hs : MeasurableSet {a : NNReal × Nat | a.1 <= s}) :
    mu.restrict {a : NNReal × Nat | a.1 <= s} + mu.restrict {a : NNReal × Nat | s < a.1} = mu := by sorry
