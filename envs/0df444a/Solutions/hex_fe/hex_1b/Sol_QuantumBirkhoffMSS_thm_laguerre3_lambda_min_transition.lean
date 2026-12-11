-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_laguerre3_lambda_min_transition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:39:55.284474+00:00
-- url     : https://prove2.me/submissions/eb0681e9-d298-4a86-abc7-e44918bd102b

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution (m : Int) :
    (3 * m - 8) * (3 * m - 8) * (3 * m - 8) - 9 * m * ((3 * m - 8) * (3 * m - 8)) +
    27 * m * ((m - 1) * (3 * m - 8)) - 27 * m * ((m - 1) * (m - 2)) =
    2 * (81 * m - 256) := by
  have hsq : (3 * m - 8) * (3 * m - 8) = 9 * (m * m) - 48 * m + 64 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : 3 * m * (3 * m) = 9 * (m * m) := by
      rw [Int.mul_assoc 3 m (3 * m), Int.mul_comm m (3 * m), Int.mul_assoc 3 m m,
          ← Int.mul_assoc 3 3 (m * m)]; rfl
    rw [a1]; omega
  have hcub : (3 * m - 8) * (3 * m - 8) * (3 * m - 8) =
      27 * (m * m * m) - 216 * (m * m) + 576 * m - 512 := by
    rw [hsq, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have a1 : 9 * (m * m) * (3 * m) = 27 * (m * m * m) := by
      rw [Int.mul_assoc 9, Int.mul_comm (m*m) (3*m), Int.mul_assoc 3 m (m*m),
          ← Int.mul_assoc 9 3, ← Int.mul_assoc m m m]; rfl
    have a2 : 48 * m * (3 * m) = 144 * (m * m) := by
      rw [Int.mul_assoc 48, Int.mul_comm m (3*m), Int.mul_assoc 3 m m, ← Int.mul_assoc 48 3]; rfl
    have a3 : 9 * (m * m) * 8 = 72 * (m * m) := by
      rw [Int.mul_comm _ 8, ← Int.mul_assoc 8 9]; rfl
    rw [a1, a2, a3]; omega
  have h2 : 9 * m * ((3 * m - 8) * (3 * m - 8)) =
      81 * (m * m * m) - 432 * (m * m) + 576 * m := by
    rw [hsq, Int.mul_add, Int.mul_sub]
    have a1 : 9 * m * (9 * (m * m)) = 81 * (m * m * m) := by
      rw [Int.mul_assoc 9, Int.mul_comm m (9*(m*m)), Int.mul_assoc 9 (m*m) m,
          ← Int.mul_assoc 9 9]; rfl
    have a2 : 9 * m * (48 * m) = 432 * (m * m) := by
      rw [Int.mul_assoc 9, Int.mul_comm m (48*m), Int.mul_assoc 48 m m, ← Int.mul_assoc 9 48]; rfl
    rw [a1, a2]; omega
  have h3 : 27 * m * ((m - 1) * (3 * m - 8)) =
      81 * (m * m * m) - 297 * (m * m) + 216 * m := by
    have t : (m - 1) * (3 * m - 8) = 3 * (m * m) - 11 * m + 8 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
      have a1 : m * (3 * m) = 3 * (m * m) := by rw [Int.mul_comm, Int.mul_assoc]
      rw [a1]; omega
    rw [t, Int.mul_add, Int.mul_sub]
    have a1 : 27 * m * (3 * (m * m)) = 81 * (m * m * m) := by
      rw [Int.mul_assoc 27, Int.mul_comm m (3*(m*m)), Int.mul_assoc 3 (m*m) m,
          ← Int.mul_assoc 27 3]; rfl
    have a2 : 27 * m * (11 * m) = 297 * (m * m) := by
      rw [Int.mul_assoc 27, Int.mul_comm m (11*m), Int.mul_assoc 11 m m, ← Int.mul_assoc 27 11]; rfl
    rw [a1, a2]; omega
  have h4 : 27 * m * ((m - 1) * (m - 2)) =
      27 * (m * m * m) - 81 * (m * m) + 54 * m := by
    have t : (m - 1) * (m - 2) = m * m - 3 * m + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_comm m 2]; omega
    rw [t, Int.mul_add, Int.mul_sub]
    have a1 : 27 * m * (m * m) = 27 * (m * m * m) := by rw [Int.mul_assoc, Int.mul_assoc]
    have a2 : 27 * m * (3 * m) = 81 * (m * m) := by
      rw [Int.mul_assoc 27, Int.mul_comm m (3*m), Int.mul_assoc 3 m m, ← Int.mul_assoc 27 3]; rfl
    rw [a1, a2]; omega
  rw [hcub, h2, h3, h4]; omega
