-- Prove2me | solution 1 for YM191Core.thm2_su3_L3_casimir_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:35:50.308388+00:00
-- url     : https://prove2.me/submissions/8c165c1f-4c63-4b2f-ad6c-1e2603590967

import Theorems.hex_37.hex_31.Thm_YM191Core_add_le_add_c
import Theorems.hex_af.hex_d8.Thm_YM191Core_add_le_add_left_c
import Theorems.hex_94.hex_04.Thm_YM191Core_add_le_add_right_c
import Theorems.hex_31.hex_e5.Thm_YM191Core_le_add_left_c
import Theorems.hex_93.hex_b4.Thm_YM191Core_le_add_right_c
import Theorems.hex_7a.hex_08.Thm_YM191Core_mul_le_mul_left_c
import Theorems.hex_83.hex_03.Thm_YM191Core_mul_le_mul_right_c
import Theorems.hex_13.hex_8b.Thm_YM191Core_succ_add_c
import Theorems.hex_60.hex_a0.Thm_YM191Core_succ_mul_c
import Theorems.hex_d0.hex_3e.Thm_YM191Core_zero_add_c
import Theorems.hex_9b.hex_fe.Thm_YM191Core_zero_mul_c

open YM191Core

theorem solution (p q : Nat) (h : 3 ≤ p + q) :
    16 ≤ p * p + p * q + q * q + 3 * (p + q) := by
  cases p with
  | zero =>
    rw [zero_add_c] at h
    have hq2 : 9 ≤ q * q := Nat.le_trans (mul_le_mul_right_c 3 h) (mul_le_mul_left_c q h)
    have hq3 : 9 ≤ 3 * q := mul_le_mul_left_c 3 h
    have h18 : 18 ≤ q * q + 3 * q := add_le_add_c hq2 hq3
    rw [zero_mul_c, zero_mul_c, zero_add_c, zero_add_c]
    exact Nat.le_trans (by decide : 16 ≤ 18) h18
  | succ p1 =>
    cases p1 with
    | zero =>
      have hq : 2 ≤ q := by
        rw [succ_add_c, zero_add_c] at h
        exact Nat.le_of_succ_le_succ h
      have hq2 : 4 ≤ q * q := Nat.le_trans (mul_le_mul_right_c 2 hq) (mul_le_mul_left_c q hq)
      have h3 : 9 ≤ 3 * (1 + q) := mul_le_mul_left_c 3 h
      have h1 : 1 * 1 = 1 := rfl
      have h2 : 1 * q = q := by rw [succ_mul_c, zero_mul_c, zero_add_c]
      rw [h1, h2]
      exact add_le_add_c (add_le_add_c (add_le_add_left_c 1 hq) hq2) h3
    | succ p2 =>
      cases p2 with
      | zero =>
        have hq : 1 ≤ q := by
          rw [succ_add_c, succ_add_c, zero_add_c] at h
          exact Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)
        have hq2 : 1 ≤ q * q := Nat.le_trans (mul_le_mul_right_c 1 hq) (mul_le_mul_left_c q hq)
        have h2q : 2 ≤ 2 * q := mul_le_mul_left_c 2 hq
        have h3 : 9 ≤ 3 * (2 + q) := mul_le_mul_left_c 3 h
        exact add_le_add_c (add_le_add_c (add_le_add_left_c 4 h2q) hq2) h3
      | succ p3 =>
        have hp : 3 ≤ p3 + 3 := le_add_left_c p3 3
        have hp2 : 9 ≤ (p3 + 3) * (p3 + 3) :=
          Nat.le_trans (mul_le_mul_right_c 3 hp) (mul_le_mul_left_c (p3 + 3) hp)
        have h3 : 9 ≤ 3 * (p3 + 3 + q) := mul_le_mul_left_c 3 h
        have h18 : 18 ≤ (p3 + 3) * (p3 + 3) + 3 * (p3 + 3 + q) := add_le_add_c hp2 h3
        have hmono : (p3 + 3) * (p3 + 3) + 3 * (p3 + 3 + q) ≤
                     (p3 + 3) * (p3 + 3) + (p3 + 3) * q + q * q + 3 * (p3 + 3 + q) :=
          add_le_add_right_c _ (Nat.le_trans (le_add_right_c _ _) (le_add_right_c _ _))
        exact Nat.le_trans (by decide : 16 ≤ 18) (Nat.le_trans h18 hmono)
