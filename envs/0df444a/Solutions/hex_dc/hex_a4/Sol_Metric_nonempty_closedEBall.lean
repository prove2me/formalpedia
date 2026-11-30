-- Prove2me | solution 1 for Metric.nonempty_closedEBall
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T12:58:20.789363+00:00
-- url     : https://prove2.me/submissions/9b1e21ac-51db-49a1-aa37-c95a745990ff

import Mathlib

open ENNReal NNReal Metric

set_option autoImplicit false

theorem solution {E : Type*} [PseudoEMetricSpace E] {x : E} {r : ℝ≥0∞} :
    (closedEBall x r).Nonempty := by
  exact ⟨x, by simp⟩
