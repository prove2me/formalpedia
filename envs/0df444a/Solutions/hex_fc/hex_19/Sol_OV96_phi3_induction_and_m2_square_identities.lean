-- Prove2me | solution 1 for OV96.phi3_induction_and_m2_square_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:18:45.967646+00:00
-- url     : https://prove2.me/submissions/910a0ede-38b5-4a57-a04f-faa920d13dd3

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6
import Theorems.hex_16.hex_e9.Thm_OV96_int_sq_nonneg

open OV96

theorem solution (n r : Int) :
    (n * ((n - 2) * (n - 3) + (n - 1)) - (n - 1) * (n - 1) * (n - 2) = 2) ∧
    ((n - 3) * n + 2 = (n - 1) * (n - 2)) ∧
    (3 * (1 - r + r * r) - (2 - r) * (1 + r) = (2 * r - 1) * (2 * r - 1)) ∧
    (0 ≤ 3 * (1 - r + r * r) - (2 - r) * (1 + r)) := by
  have h1 : n * ((n - 2) * (n - 3) + (n - 1)) - (n - 1) * (n - 1) * (n - 2) = 2 := by
    have eA : (n - 2) * (n - 3) = n * n - 5 * n + 6 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have : n * 3 = 3 * n := Int.mul_comm n 3
      omega
    have eB : (n - 1) * (n - 1) = n * n - 2 * n + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have : n * 1 = n := Int.mul_one n
      omega
    rw [eA, eB]
    have eL : n * (n * n - 5 * n + 6 + (n - 1)) = n * (n * n) - 4 * (n * n) + 5 * n := by
      have : n * n - 5 * n + 6 + (n - 1) = n * n - 4 * n + 5 := by omega
      rw [this, Int.mul_add, Int.mul_sub]
      have m1 : n * (4 * n) = 4 * (n * n) := by
        rw [← Int.mul_assoc, Int.mul_comm n 4, Int.mul_assoc]
      have m2 : n * 5 = 5 * n := Int.mul_comm n 5
      omega
    have eR : (n * n - 2 * n + 1) * (n - 2) = n * (n * n) - 4 * (n * n) + 5 * n - 2 := by
      rw [Int.mul_sub, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
      have m1 : n * n * n = n * (n * n) := Int.mul_assoc n n n
      have m2 : 2 * n * n = 2 * (n * n) := Int.mul_assoc 2 n n
      have m3 : n * n * 2 = 2 * (n * n) := Int.mul_comm (n * n) 2
      have m4 : 2 * n * 2 = 4 * n := by
        calc 2 * n * 2 = 2 * (2 * n) := by rw [Int.mul_comm]
          _ = 2 * 2 * n := by rw [← Int.mul_assoc]
          _ = 4 * n := by rfl
      omega
    omega
  have h2 : (n - 3) * n + 2 = (n - 1) * (n - 2) := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have : n * 2 = 2 * n := Int.mul_comm n 2
    omega
  have h3 : 3 * (1 - r + r * r) - (2 - r) * (1 + r) = (2 * r - 1) * (2 * r - 1) := by
    have e1 : (2 - r) * (1 + r) = 2 + r - r * r := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
    have e2 : (2 * r - 1) * (2 * r - 1) = 4 * (r * r) - 4 * r + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have m1 : 2 * r * (2 * r) = 4 * (r * r) := by
        calc 2 * r * (2 * r) = (2 * r * 2) * r := by rw [← Int.mul_assoc]
          _ = (2 * (2 * r)) * r := by rw [Int.mul_comm (2 * r) 2]
          _ = (4 * r) * r := by rw [← Int.mul_assoc]; rfl
          _ = 4 * (r * r) := by rw [Int.mul_assoc]
      omega
    omega
  exact ⟨h1, h2, h3, by rw [h3]; exact int_sq_nonneg (2 * r - 1)⟩
