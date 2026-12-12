-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.d4_triality_collapse_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:28:16.797655+00:00
-- url     : https://prove2.me/submissions/10a6a90a-269c-4a5e-b859-6a5ac5a73ec0

import Mathlib

theorem solution (n : Int) (hn : n ≥ 4) :
    (2 * (n - 3) = n - 2 ↔ n = 4) ∧
    (-(3 * n - 4) = -2 * (n - 2) * (n - 2) ↔ n = 4) ∧
    (2 * n - 1 = 6 * n - 17 ↔ n = 4) ∧
    (6 * n - 5 = 10 * n - 21 ↔ n = 4) := by
  refine ⟨by omega, ⟨fun h => ?_, fun h => by subst h; norm_num⟩, by omega, by omega⟩
  have : (n - 4) * (2 * n - 3) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h | h <;> omega
