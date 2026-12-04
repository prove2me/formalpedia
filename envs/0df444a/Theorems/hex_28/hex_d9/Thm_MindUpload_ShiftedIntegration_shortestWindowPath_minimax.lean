-- Prove2me | Theorems.hex_28.hex_d9.Thm_MindUpload_ShiftedIntegration_shortestWindowPath_minimax
-- name    : MindUpload.ShiftedIntegration.shortestWindowPath_minimax
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-04T04:31:37.643087+00:00
-- url     : https://prove2.me/theorems/28d9f933-9c91-595c-a3d2-c24ef3cf6360
-- title:
--   Sharp noise bound for overlapping integration windows via a shortest path
-- statement:
--   Each measured time window gives a noisy difference between two values of an unknown cumulative signed signal. Regard window endpoints as vertices and the allowed measurement error as the cost of a window edge. Suppose a symmetric distance with zero diagonal and triangle inequality is bounded by the budgets on the measured edges, and a path from s to t attains this distance in total edge budget. Prove that summing readings along that path estimates the cumulative difference with worst-case error at most the path budget. Prove also that no estimator can uniformly improve the bound: for the observation vector with every window reading equal to zero, every guessed value has error at least that distance on some feasible signal. The path/distance certificate is given; the theorem does not establish it for a particular sensor, nor assume nonnegative activity or a stochastic noise law.
-- source:
--   https://mind-upload.com/action.html

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace MindUpload.ShiftedIntegration

theorem shortestWindowPath_minimax
    {V : Type*} (E : V → V → Prop) (d w : V → V → ℝ)
    (hdw : ∀ a b, E a b → d a b ≤ w a b)
    (hzero : ∀ a, d a a = 0)
    (hsymm : ∀ a b, d a b = d b a)
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (s t : V) (p : ℕ → V) (n : ℕ)
    (hstart : p 0 = s) (hend : p n = t)
    (hedge : ∀ i < n, E (p i) (p (i + 1)))
    (hpath : (∑ i ∈ Finset.range n, w (p i) (p (i + 1))) = d s t) :
    (∀ (x : V → ℝ) (y : V → V → ℝ),
      (∀ a b, E a b → |(x b - x a) - y a b| ≤ w a b) →
      |(x t - x s) - (∑ i ∈ Finset.range n, y (p i) (p (i + 1)))| ≤ d s t) ∧
    (∀ z : ℝ, ∃ x : V → ℝ,
      (∀ a b, E a b → |x b - x a| ≤ w a b) ∧
      d s t ≤ |(x t - x s) - z|) := by sorry
end MindUpload.ShiftedIntegration
