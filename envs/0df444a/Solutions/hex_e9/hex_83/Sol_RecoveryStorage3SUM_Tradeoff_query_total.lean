-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.query_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:31:12.661936+00:00
-- url     : https://prove2.me/submissions/6fea2c7a-9093-4c80-b80c-fd6a81b91430

import Mathlib

set_option autoImplicit false

theorem solution (n δ t cJ Rsz p Trec C : ℝ) (hn : 3 ≤ n) (hcJ : 0 ≤ cJ) (hC : 0 ≤ C)
    (hR0 : 0 ≤ Rsz) (hR : Rsz ≤ 3 * n ^ (1 - δ)) (hp0 : 0 ≤ p)
    (hp : p ≤ 2 * n ^ (2 - δ) * Real.log n ^ 3)
    (hrec : Trec ≤ C * n ^ (1 + δ + t) * Real.log n ^ 4) :
    Rsz * n + cJ * Real.log n * p + Trec ≤
      (3 + 2 * cJ + C) * (n ^ (2 - δ) + n ^ (1 + δ + t)) * Real.log n ^ 4 := by
  have hn0 : 0 < n := by linarith
  have hl : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]; have := Real.exp_one_lt_d9; linarith
  have hl4 : 1 ≤ Real.log n ^ 4 := one_le_pow₀ hl
  set l := Real.log n
  have ha : 0 < n ^ (2 - δ) := Real.rpow_pos_of_pos hn0 _
  have hb : 0 < n ^ (1 + δ + t) := Real.rpow_pos_of_pos hn0 _
  have h1 : Rsz * n ≤ 3 * n ^ (2 - δ) := by
    have : 3 * n ^ (1 - δ) * n = 3 * n ^ (2 - δ) := by
      rw [mul_assoc, ← Real.rpow_add_one hn0.ne']; congr 2; ring
    nlinarith
  have h1' : Rsz * n ≤ 3 * n ^ (2 - δ) * l ^ 4 := by nlinarith
  have h2 : cJ * l * p ≤ 2 * cJ * n ^ (2 - δ) * l ^ 4 := by
    have hl0 : 0 ≤ cJ * l := by positivity
    calc cJ * l * p ≤ cJ * l * (2 * n ^ (2 - δ) * l ^ 3) := mul_le_mul_of_nonneg_left hp hl0
      _ = 2 * cJ * n ^ (2 - δ) * l ^ 4 := by ring
  have hx : 0 ≤ cJ * n ^ (1 + δ + t) * l ^ 4 := by positivity
  have hy : 0 ≤ C * n ^ (2 - δ) * l ^ 4 := by positivity
  have hz : 0 ≤ n ^ (1 + δ + t) * l ^ 4 := by positivity
  nlinarith
