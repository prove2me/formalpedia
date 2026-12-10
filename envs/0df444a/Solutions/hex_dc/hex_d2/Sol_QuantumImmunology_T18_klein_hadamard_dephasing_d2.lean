-- Prove2me | solution 1 for QuantumImmunology.T18_klein_hadamard_dephasing_d2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:40:41.306968+00:00
-- url     : https://prove2.me/submissions/0ce3ac74-c776-48b9-a83a-d91e4dcccf55

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
theorem solution (_a _d b c : Int) :
    0 ≤ 2 * (b * b + c * c) := by
  have h1 : 0 ≤ b * b := mul_self_nonneg b
  have h2 : 0 ≤ c * c := mul_self_nonneg c
  linarith
