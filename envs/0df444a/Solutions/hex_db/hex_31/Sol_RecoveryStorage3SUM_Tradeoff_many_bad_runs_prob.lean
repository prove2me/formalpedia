-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.many_bad_runs_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:34:48.025187+00:00
-- url     : https://prove2.me/submissions/3cf25991-3918-4cd1-97b1-d1907148e4c1

import Theorems.hex_90.hex_e3.Thm_RecoveryStorage3SUM_Tradeoff_many_bad_coords_count

set_option autoImplicit false

open RecoveryStorage3SUM.Tradeoff in
theorem solution {α : Type} [DecidableEq α] (m : ℕ) (S Bad : Finset α) (hS : 0 < S.card) :
    (((Fintype.piFinset (fun _ : Fin (2 * m) => S)).filter
        (fun f => m ≤ (Finset.univ.filter (fun j => f j ∈ Bad)).card)).card : ℝ) /
        (S.card : ℝ) ^ (2 * m) ≤ (4 * (Bad.card : ℝ) / S.card) ^ m := by
  have h := many_bad_coords_count (2 * m) m S Bad
  have hsub : 2 * m - m = m := by omega
  rw [hsub] at h
  have hch : (2 * m).choose m ≤ 4 ^ m := by
    have := Nat.choose_le_two_pow (2 * m) m
    calc (2 * m).choose m ≤ 2 ^ (2 * m) := this
      _ = 4 ^ m := by rw [pow_mul]; norm_num
  have hS' : (0 : ℝ) < S.card := by exact_mod_cast hS
  have h2 : (((Fintype.piFinset (fun _ : Fin (2 * m) => S)).filter
        (fun f => m ≤ (Finset.univ.filter (fun j => f j ∈ Bad)).card)).card : ℝ) ≤
      4 ^ m * ((Bad.card : ℝ) ^ m * (S.card : ℝ) ^ m) := by
    have h3 : (((Fintype.piFinset (fun _ : Fin (2 * m) => S)).filter
        (fun f => m ≤ (Finset.univ.filter (fun j => f j ∈ Bad)).card)).card) ≤
        4 ^ m * (Bad.card ^ m * S.card ^ m) :=
      h.trans (Nat.mul_le_mul_right _ hch)
    exact_mod_cast h3
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ 4 ^ m * ((Bad.card : ℝ) ^ m * (S.card : ℝ) ^ m) := h2
    _ = (4 * (Bad.card : ℝ) / S.card) ^ m * (S.card : ℝ) ^ (2 * m) := by
        rw [div_pow, mul_pow, pow_mul]
        field_simp
        ring
