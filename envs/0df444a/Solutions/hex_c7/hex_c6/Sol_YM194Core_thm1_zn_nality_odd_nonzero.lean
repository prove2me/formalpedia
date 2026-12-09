-- Prove2me | solution 1 for YM194Core.thm1_zn_nality_odd_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:59:05.98663+00:00
-- url     : https://prove2.me/submissions/141b94a8-69e3-40b0-ab6d-4f26e1df7010

import Theorems.hex_9c.hex_79.Thm_YM194Core_le_add_left_c
import Theorems.hex_2f.hex_2f.Thm_YM194Core_not_succ_le_self
import Theorems.hex_b2.hex_25.Thm_YM194Core_succ_mul_c
import Theorems.hex_e2.hex_5e.Thm_YM194Core_zero_mul_c

open YM194Core

theorem solution (m N : Nat) (h : 2 * m + 1 < N) :
    ∀ q : Nat, q * N ≠ 2 * m + 1 := by
  intro q heq
  cases q with
  | zero =>
    have hz : 0 = 2 * m + 1 := Eq.trans (zero_mul_c N).symm heq
    exact Nat.noConfusion hz
  | succ q' =>
    have hmul : (q' + 1) * N = q' * N + N := succ_mul_c q' N
    have hle1 : N ≤ q' * N + N := le_add_left_c N (q' * N)
    have hle2 : N ≤ (q' + 1) * N := Eq.mp (congrArg (N ≤ ·) hmul.symm) hle1
    have hle3 : N ≤ 2 * m + 1 := Eq.mp (congrArg (N ≤ ·) heq) hle2
    have hlt : 2 * m + 1 + 1 ≤ 2 * m + 1 := Nat.le_trans h hle3
    exact not_succ_le_self (2 * m + 1) hlt
