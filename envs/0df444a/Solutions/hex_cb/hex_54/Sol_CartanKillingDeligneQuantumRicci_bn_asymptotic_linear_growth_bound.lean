-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.bn_asymptotic_linear_growth_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:35:40.12483+00:00
-- url     : https://prove2.me/submissions/2c542e43-3e3d-4064-9322-577767811f50

import Mathlib

theorem solution (n : Int) (hn : n ≥ 3) :
    let n2 := n * n
    let n3 := n2 * n
    let n4 := n2 * n2
    let n5 := n4 * n
    let P := 2 * n2 - 2 * n - 1
    let A := 8 * n * (2 * n - 3) * P
    let B := 2 * (2 * n - 3) * (16 * n4 - 30 * n3 + 6 * n2 + 11 * n - 4)
    let C := (n - 1) * (24 * n5 - 96 * n4 + 98 * n3 + 22 * n2 - 67 * n + 20)
    A * ((n - 3) * (n - 3)) - 2 * B * (n - 3) + 4 * C > 0 ∧
    A * ((n - 2) * (n - 2)) - 2 * B * (n - 2) + 4 * C < 0 ∧
    A * (n - 3) < B := by
  intro n2 n3 n4 n5 P A B C
  obtain ⟨m, rfl⟩ : ∃ m : Int, n = m + 3 := ⟨n - 3, by ring⟩
  have hm : 0 ≤ m := by omega
  simp only [n2, n3, n4, n5, P, A, B, C]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7]
