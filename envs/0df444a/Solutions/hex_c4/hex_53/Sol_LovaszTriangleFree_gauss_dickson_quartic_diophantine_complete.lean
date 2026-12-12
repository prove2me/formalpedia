-- Prove2me | solution 1 for LovaszTriangleFree.gauss_dickson_quartic_diophantine_complete
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:42:21.656048+00:00
-- url     : https://prove2.me/submissions/e16062a9-58a9-4110-9051-6d9a14b3e46c

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G
import Theorems.hex_bc.hex_d7.Thm_LovaszTriangleFree_int_sq_nonneg

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution
    (a b p : Int)
    (hp : p = a * a + b * b)
    (ha : a % 4 = 1)
    (hb : b % 2 = 0)
    (hzero : p - 11 - 6 * a = 0) :
    (a - 3) * (a - 3) + b * b = 20 ∧ (p = 17 ∨ p = 41) := by
  have hcircle : (a - 3) * (a - 3) + b * b = 20 := by grind
  have hab_b : b * b ≤ 20 := by
    have hsq : 0 ≤ (a - 3) * (a - 3) := int_sq_nonneg (a - 3)
    omega
  have hab_a : (a - 3) * (a - 3) ≤ 20 := by
    have hsq : 0 ≤ b * b := int_sq_nonneg b
    omega
  have hb_lo : -4 ≤ b := by
    by_cases h : -4 ≤ b
    · exact h
    · have hnb : 5 ≤ -b := by omega
      have hm : 5 * 5 ≤ (-b) * (-b) := Int.mul_le_mul hnb hnb (by omega) (by omega)
      have heq : (-b) * (-b) = b * b := Int.neg_mul_neg b b
      omega
  have hb_hi : b ≤ 4 := by
    by_cases h : b ≤ 4
    · exact h
    · have hgt : 5 ≤ b := by omega
      have hm : 5 * 5 ≤ b * b := Int.mul_le_mul hgt hgt (by omega) (by omega)
      omega
  have ha_lo : -1 ≤ a := by
    by_cases h : -1 ≤ a
    · exact h
    · have hnb : 5 ≤ 3 - a := by omega
      have hm : 5 * 5 ≤ (3 - a) * (3 - a) := Int.mul_le_mul hnb hnb (by omega) (by omega)
      have heq : (3 - a) * (3 - a) = (a - 3) * (a - 3) := by grind
      omega
  have ha_hi : a ≤ 7 := by
    by_cases h : a ≤ 7
    · exact h
    · have hgt : 5 ≤ a - 3 := by omega
      have hm : 5 * 5 ≤ (a - 3) * (a - 3) := Int.mul_le_mul hgt hgt (by omega) (by omega)
      omega
  refine ⟨hcircle, ?_⟩
  have ha_cases : a = 1 ∨ a = 5 := by omega
  rcases ha_cases with rfl | rfl
  · omega
  · omega
