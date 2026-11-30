-- Prove2me | solution 1 for Metric.IsSeparated.pairwiseDisjoint_closedEBall
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T17:39:49.434872+00:00
-- url     : https://prove2.me/submissions/b606cf97-a969-40ee-8e49-b020d8e169c3

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.MetricSpace.MetricSeparated



open ENNReal NNReal

open Metric

theorem solution {E : Type*} [PseudoEMetricSpace E]
    {s : Set E} {ε : ℝ≥0∞} (hs : IsSeparated ε s) :
    s.PairwiseDisjoint (Metric.closedEBall · (ε / 2)) := by
  intro x hx y hy hxy
  rw [Function.onFun_apply, Set.disjoint_left]
  intro z hz hz'
  rw [Metric.mem_closedEBall'] at hz hz'
  rw [edist_comm y z] at hz'
  have h1 : edist x y ≤ ε := by
    calc edist x y ≤ edist x z + edist z y := edist_triangle x z y
      _ ≤ ε / 2 + ε / 2 := add_le_add hz hz'
      _ = ε := ENNReal.add_halves ε
  exact absurd (hs hx hy hxy) (not_lt.2 h1)
