-- Prove2me | solution 2 for YmCoexistence.gaussian_jacobian_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:19:00.156921+00:00
-- url     : https://prove2.me/submissions/613395ce-2543-442a-b745-4ea4dc41a880

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD
import Theorems.hex_e3.hex_93.Thm_YmCoexistence_add_assoc_pure
import Theorems.hex_6b.hex_ef.Thm_YmCoexistence_add_comm_pure
import Theorems.hex_1f.hex_8f.Thm_YmCoexistence_add_le_add_left_pure
import Theorems.hex_d4.hex_b4.Thm_YmCoexistence_add_le_add_pure
import Theorems.hex_01.hex_c4.Thm_YmCoexistence_add_mul_pure
import Theorems.hex_c4.hex_4a.Thm_YmCoexistence_le_add_right_pure
import Theorems.hex_ea.hex_e5.Thm_YmCoexistence_mul_add_pure
import Theorems.hex_17.hex_74.Thm_YmCoexistence_mul_assoc_pure
import Theorems.hex_ed.hex_b6.Thm_YmCoexistence_mul_comm_pure
import Theorems.hex_6f.hex_d4.Thm_YmCoexistence_mul_le_mul_left_pure
import Theorems.hex_46.hex_ce.Thm_YmCoexistence_sq_add_pure
import Theorems.hex_d1.hex_6c.Thm_YmCoexistence_succ_mul_pure
import Theorems.hex_49.hex_79.Thm_YmCoexistence_zero_add_pure
import Theorems.hex_4f.hex_e3.Thm_YmCoexistence_zero_mul_pure

open YmCoexistence

theorem solution (a b : Nat) (h : b ≤ a) :
    (a + b) * (a + b) * (a + b) ≤ (a + 2 * b) * (a + 2 * b) * a := by
  have two_b : 2 * b = b + b := by
    change (0 + 1 + 1) * b = b + b
    rw [add_mul_pure, add_mul_pure, zero_mul_pure, zero_add_pure]
    have one_b : 1 * b = b := by
      change (0 + 1) * b = b
      rw [succ_mul_pure, zero_mul_pure, zero_add_pure]
    rw [one_b]
  have hstep1 : a + 2 * b = (a + b) + b := by
    rw [two_b, ← add_assoc_pure]
  rw [hstep1]
  have hsq : ((a + b) + b) * ((a + b) + b) =
      (a + b) * (a + b) + ((a + b) * b + (a + b) * b) + b * b :=
    sq_add_pure (a + b) b
  rw [hsq]
  rw [mul_add_pure ((a + b) * (a + b)) a b]
  rw [add_mul_pure ((a + b) * (a + b) + ((a + b) * b + (a + b) * b)) (b * b) a]
  rw [add_mul_pure ((a + b) * (a + b)) ((a + b) * b + (a + b) * b) a]
  rw [add_assoc_pure ((a + b) * (a + b) * a) (((a + b) * b + (a + b) * b) * a) (b * b * a)]
  apply add_le_add_left_pure
  rw [sq_add_pure a b]
  rw [add_mul_pure (a * a + (a * b + a * b)) (b * b) b]
  rw [add_mul_pure (a * a) (a * b + a * b) b]
  have hR1 : ((a + b) * b + (a + b) * b) * a =
      (a * a * b + a * b * b) + (a * a * b + a * b * b) := by
    rw [add_mul_pure ((a + b) * b) ((a + b) * b) a]
    have hhalf : (a + b) * b * a = a * a * b + a * b * b := by
      rw [add_mul_pure a b b, add_mul_pure (a * b) (b * b) a]
      have e1 : a * b * a = a * a * b := by
        rw [mul_comm_pure (a * b) a, ← mul_assoc_pure a a b]
      have e2 : b * b * a = a * b * b := by
        rw [mul_comm_pure (b * b) a, ← mul_assoc_pure a b b]
      rw [e1, e2]
    rw [hhalf]
  rw [hR1]
  rw [add_mul_pure (a * b) (a * b) b]
  have h_mid : a * a * b + (a * b * b + a * b * b) ≤
               (a * a * b + a * b * b) + (a * a * b + a * b * b) := by
    rw [← add_assoc_pure (a * a * b) (a * b * b) (a * b * b)]
    apply add_le_add_left_pure
    rw [add_comm_pure (a * a * b) (a * b * b)]
    exact le_add_right_pure (a * b * b) (a * a * b)
  have h_tail : b * b * b ≤ b * b * a := mul_le_mul_left_pure (b * b) h
  exact add_le_add_pure h_mid h_tail
