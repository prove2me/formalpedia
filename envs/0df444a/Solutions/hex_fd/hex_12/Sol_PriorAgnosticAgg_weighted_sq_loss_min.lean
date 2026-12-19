-- Prove2me | solution 1 for PriorAgnosticAgg.weighted_sq_loss_min
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:24:17.696574+00:00
-- url     : https://prove2.me/submissions/2b562cfb-f239-4238-ac0b-7161ecbdf443

import Mathlib

namespace PriorAgnosticAgg

/-- The aggregator's optimal response to a known two-point adversary (arXiv:2604.24517v2, proof of
Theorem 3.4, p. 15): on a report profile reached with probability `w_A` under `π_A` (omniscient forecast
`a`) and `w_B` under `π_B` (omniscient forecast `b`), with `w_A + w_B > 0`, the forecast
`c* = (w_A a + w_B b)/(w_A + w_B)` minimizes `w_A (c − a)² + w_B (c − b)²`, and the minimum is
`w_A w_B (a − b)² / (w_A + w_B)`. -/
theorem weighted_sq_loss_min (wA wB a b : ℝ) (hA : 0 ≤ wA) (hB : 0 ≤ wB) (hpos : 0 < wA + wB) :
    (∀ c : ℝ, wA * wB * (a - b) ^ 2 / (wA + wB) ≤ wA * (c - a) ^ 2 + wB * (c - b) ^ 2) ∧
    wA * ((wA * a + wB * b) / (wA + wB) - a) ^ 2 + wB * ((wA * a + wB * b) / (wA + wB) - b) ^ 2
      = wA * wB * (a - b) ^ 2 / (wA + wB) := by
  have hne : wA + wB ≠ 0 := hpos.ne'
  have key : ∀ c : ℝ, wA * (c - a) ^ 2 + wB * (c - b) ^ 2
      = (wA + wB) * (c - (wA * a + wB * b) / (wA + wB)) ^ 2 + wA * wB * (a - b) ^ 2 / (wA + wB) := by
    intro c; field_simp; ring
  refine ⟨fun c => ?_, ?_⟩
  · rw [key c]; nlinarith [sq_nonneg (c - (wA * a + wB * b) / (wA + wB))]
  · rw [key]; simp

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (wA wB a b : ℝ) (hA : 0 ≤ wA) (hB : 0 ≤ wB) (hpos : 0 < wA + wB) :
    (∀ c : ℝ, wA * wB * (a - b) ^ 2 / (wA + wB) ≤ wA * (c - a) ^ 2 + wB * (c - b) ^ 2) ∧
    wA * ((wA * a + wB * b) / (wA + wB) - a) ^ 2 + wB * ((wA * a + wB * b) / (wA + wB) - b) ^ 2
      = wA * wB * (a - b) ^ 2 / (wA + wB) :=
  weighted_sq_loss_min wA wB a b hA hB hpos
