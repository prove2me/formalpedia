-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_traceless_3x3_concentration
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:39:04.971452+00:00
-- url     : https://prove2.me/submissions/0b2422a7-208b-4349-879b-db79792b38e8

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ
import Theorems.hex_04.hex_a8.Thm_QuantumBirkhoffMSS_int_sq_nonneg

open QuantumBirkhoffMSS

theorem solution (k1 k2 k3 : Int) (htr : k1 + k2 + k3 = 0) :
    3 * (k1 * k1) ≤ 2 * (k1 * k1 + k2 * k2 + k3 * k3) := by
  have hk1 : k1 = -(k2 + k3) := by omega
  rw [hk1]
  have hid : 2 * ((-(k2 + k3)) * (-(k2 + k3)) + k2 * k2 + k3 * k3) -
      3 * ((-(k2 + k3)) * (-(k2 + k3))) = (k2 - k3) * (k2 - k3) := by
    have s1 : (-(k2 + k3)) * (-(k2 + k3)) = k2 * k2 + 2 * (k2 * k3) + k3 * k3 := by
      rw [Int.neg_mul_neg, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm k3 k2]; omega
    have s2 : (k2 - k3) * (k2 - k3) = k2 * k2 - 2 * (k2 * k3) + k3 * k3 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm k3 k2]; omega
    rw [s1, s2]; omega
  have hsq : 0 ≤ (k2 - k3) * (k2 - k3) := int_sq_nonneg (k2 - k3)
  omega
