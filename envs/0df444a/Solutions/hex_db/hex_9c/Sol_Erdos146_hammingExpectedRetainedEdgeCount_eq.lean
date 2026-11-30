-- Prove2me | solution 1 for Erdos146.hammingExpectedRetainedEdgeCount_eq
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-08-04T05:37:16.577646+00:00
-- url     : https://prove2.me/submissions/b42caefc-e072-4f3f-894d-07df6b1b7c3b

import Definitions.hex_f1.hex_3e.Def_erdos146_core2
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Theorems.hex_6f.hex_05.Thm_Erdos146_hammingRetentionMeasure_real_contains_pair
import Theorems.hex_41.hex_04.Thm_Erdos146_hammingWordEdge_sum_const

open Erdos146
open Filter Finset SimpleGraph
open scoped Topology

theorem solution
    (dimension radius : ℕ) :
    hammingExpectedRetainedEdgeCount dimension radius =
      hammingRetentionProbability dimension ^ 2 *
        ((2 ^ dimension : ℕ) : ℝ) *
        ((∑ distance ∈ Finset.range (radius + 1),
          dimension.choose distance : ℕ) : ℝ) := by
  classical
  have hpair (left right : HammingWord dimension) :
      (hammingRetentionMeasure dimension).real
          {retained : Set (Bool × HammingWord dimension) |
            (false, left) ∈ retained ∧ (true, right) ∈ retained} =
        hammingRetentionProbability dimension ^ 2 :=
    hammingRetentionMeasure_real_contains_pair
      dimension (false, left) (true, right) (by simp)
  unfold hammingExpectedRetainedEdgeCount
  simp_rw [hpair]
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    hammingWordEdge_sum_const dimension radius
      (hammingRetentionProbability dimension ^ 2)
