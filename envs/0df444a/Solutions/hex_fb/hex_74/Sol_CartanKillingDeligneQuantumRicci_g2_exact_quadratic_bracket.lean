-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.g2_exact_quadratic_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:32:08.137787+00:00
-- url     : https://prove2.me/submissions/7b11dcf7-f9a8-4095-ac45-6c27cf40f087

import Mathlib

theorem solution :
    let P (p q : Int) := 240 * p * p - 644 * p * q + 129 * q * q
    161 * 161 - 60 * 129 = 18181 ∧
    P 2180 10000 > 0 ∧
    P 2181 10000 < 0 ∧
    2181 * 120 < 161 * 10000 := by
  intro P
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩ <;> simp only [P] <;> norm_num
