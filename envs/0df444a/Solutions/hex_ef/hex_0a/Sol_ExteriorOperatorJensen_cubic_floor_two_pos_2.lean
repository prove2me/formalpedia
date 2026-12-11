-- Prove2me | solution 2 for ExteriorOperatorJensen.cubic_floor_two_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:07:50.256853+00:00
-- url     : https://prove2.me/submissions/354d7eea-0a76-4438-a68b-2ed7c2b98687

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS
import Theorems.hex_c0.hex_33.Thm_ExteriorOperatorJensen_sq_nonneg

open ExteriorOperatorJensen

theorem solution (a b M : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : a + b ≤ M) :
    6 * ((a + b) * (a * b)) ≤ M * ((a + b) * (a + b) + a * a + b * b) := by
  have hab : 0 ≤ a * b := Int.mul_nonneg ha hb
  have h4ab : 4 * (a * b) ≤ (a + b) * (a + b) := by
    have hsq := sq_nonneg (a - b)
    have e1 : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
    have e2 : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
    omega
  have h2ab : (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
    have hsq := sq_nonneg (a - b)
    have e1 : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
    have e2 : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
    omega
  -- Hence 6 * a * b <= (a + b)^2 + a^2 + b^2!
  have h6 : 6 * (a * b) ≤ (a + b) * (a + b) + a * a + b * b := by omega
  have hsum_nonneg : 0 ≤ a + b := by omega
  have step1 : (a + b) * (6 * (a * b)) ≤ (a + b) * ((a + b) * (a + b) + a * a + b * b) :=
    Int.mul_le_mul_of_nonneg_left h6 hsum_nonneg
  have hquad_nonneg : 0 ≤ (a + b) * (a + b) + a * a + b * b := by
    have s1 := sq_nonneg (a + b)
    have s2 := sq_nonneg a
    have s3 := sq_nonneg b
    omega
  have step2 : (a + b) * ((a + b) * (a + b) + a * a + b * b)
      ≤ M * ((a + b) * (a + b) + a * a + b * b) :=
    Int.mul_le_mul_of_nonneg_right hM hquad_nonneg
  have hassoc : 6 * ((a + b) * (a * b)) = (a + b) * (6 * (a * b)) := by
    rw [← Int.mul_assoc, Int.mul_comm 6 (a + b), Int.mul_assoc]
  omega
