-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.truncatedMeanLowerBoundFromTailV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:43:46.97018+00:00
-- url     : https://prove2.me/submissions/02065fcf-4e12-492c-bf7b-fb7b8989bd2d

import Mathlib.Analysis.SpecialFunctions.Exponential
open Filter Topology
open scoped NNReal ENNReal

theorem solution
    (t : Real) (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 ∧ 0 ≤ 1 - Real.exp (-t) := by
  have h : Real.exp (-t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  exact ⟨h, by linarith [Real.exp_pos (-t)]⟩
