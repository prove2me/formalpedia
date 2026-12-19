-- Prove2me | solution 2 for PriorAgnosticAgg.weighted_sq_loss_min
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T13:42:54.041423+00:00
-- url     : https://prove2.me/submissions/acd76fe1-5d65-4430-91d3-65780ab9cb89

import Mathlib
set_option autoImplicit false
namespace PriorAgnosticAgg
theorem main (wA wB a b : ℝ) (hA : 0 ≤ wA) (hB : 0 ≤ wB) (hpos : 0 < wA + wB) :
    (∀ c : ℝ, wA * wB * (a - b) ^ 2 / (wA + wB) ≤ wA * (c - a) ^ 2 + wB * (c - b) ^ 2) ∧
    wA * ((wA * a + wB * b) / (wA + wB) - a) ^ 2 + wB * ((wA * a + wB * b) / (wA + wB) - b) ^ 2
      = wA * wB * (a - b) ^ 2 / (wA + wB) := by
  have hne : wA + wB ≠ 0 := hpos.ne'
  refine ⟨fun c => ?_, ?_⟩
  · have key : wA * (c - a) ^ 2 + wB * (c - b) ^ 2 - wA * wB * (a - b) ^ 2 / (wA + wB)
        = (wA + wB) * (c - (wA * a + wB * b) / (wA + wB)) ^ 2 := by
      field_simp
      ring
    have : 0 ≤ (wA + wB) * (c - (wA * a + wB * b) / (wA + wB)) ^ 2 := by positivity
    linarith
  · field_simp
    ring
end PriorAgnosticAgg

theorem solution (wA wB a b : ℝ) (hA : 0 ≤ wA) (hB : 0 ≤ wB) (hpos : 0 < wA + wB) :
    (∀ c : ℝ, wA * wB * (a - b) ^ 2 / (wA + wB) ≤ wA * (c - a) ^ 2 + wB * (c - b) ^ 2) ∧
    wA * ((wA * a + wB * b) / (wA + wB) - a) ^ 2 + wB * ((wA * a + wB * b) / (wA + wB) - b) ^ 2
      = wA * wB * (a - b) ^ 2 / (wA + wB) :=
  PriorAgnosticAgg.main wA wB a b hA hB hpos
