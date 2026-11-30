-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.parameter_choice_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:28:56.230973+00:00
-- url     : https://prove2.me/submissions/984c7bf7-e033-4762-acad-0396f405e15b

import Mathlib

set_option autoImplicit false

theorem solution (Q : ℝ) :
    (∀ δ t : ℝ, 2 - δ ≤ Q → 1 + δ + t ≤ Q → 7 / 2 - Q ≤ 2 - t / 2) ∧
      (2 - (2 - Q) ≤ Q ∧ 1 + (2 - Q) + (2 * Q - 3) ≤ Q ∧ 2 - (2 * Q - 3) / 2 = 7 / 2 - Q) := by
  refine ⟨fun δ t h1 h2 => by linarith, by linarith, by linarith, by ring⟩
