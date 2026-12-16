-- Prove2me | solution 1 for Sublemma.MO.mo_345785
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:45:52.306051+00:00
-- url     : https://prove2.me/submissions/a3e0b0ee-f7b3-4c88-aab8-023284c09a11

import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], ∀ a b : E, ∀ R : ℝ,
    dist a b ≤ 2 * R →
    midpoint ℝ a b ∈ Metric.closedBall a R ∩ Metric.closedBall b R ∧
    Metric.closedBall (midpoint ℝ a b) (R - dist a b / 2) ⊆
      Metric.closedBall a R ∩ Metric.closedBall b R := by
  intro E _ _ a b R h
  have h1 : dist (midpoint ℝ a b) a = dist a b / 2 := by
    rw [dist_midpoint_left]
    simp only [Real.norm_eq_abs, abs_two]
    ring
  have h2 : dist (midpoint ℝ a b) b = dist a b / 2 := by
    rw [dist_midpoint_right]
    simp only [Real.norm_eq_abs, abs_two]
    ring
  refine ⟨⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · rw [Metric.mem_closedBall, h1]; linarith
  · rw [Metric.mem_closedBall, h2]; linarith
  · rw [Metric.mem_closedBall] at hx ⊢
    linarith [dist_triangle x (midpoint ℝ a b) a]
  · rw [Metric.mem_closedBall] at hx ⊢
    linarith [dist_triangle x (midpoint ℝ a b) b]
