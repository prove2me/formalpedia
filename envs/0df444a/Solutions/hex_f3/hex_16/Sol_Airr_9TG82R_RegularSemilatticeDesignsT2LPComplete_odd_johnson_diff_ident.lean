-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.odd_johnson_diff_ident
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:21:49.029166+00:00
-- url     : https://prove2.me/submissions/853879d7-c3ca-4fe5-b641-4531e20cf8b3

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution (p i : Int) :
    (4 * p + 2 - i) * (p + 1 - i) - (2 * p + 1 - i) * (2 * p + 1 - i) =
      (2 * p + 1) - (p + 1) * i := by
  have c4 : 4 * p * p = 4 * (p * p) := by ac_rfl
  have c22 : 2 * p * (2 * p) = 4 * (p * p) := by
    have : 2 * p * (2 * p) = (2 * 2) * (p * p) := by ac_rfl
    rw [this]; rfl
  have t6 : (4 * p + 2) * (p + 1) = 4 * (p * p) + 6 * p + 2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, c4]; omega
  have t7 : (2 * p + 1) * (2 * p + 1) = 4 * (p * p) + 4 * p + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, c22]; omega
  have t8 : (4 * p + 2) * i = 4 * (p * i) + 2 * i := by
    rw [Int.add_mul]
    have c : 4 * p * i = 4 * (p * i) := by ac_rfl
    rw [c]
  have t9 : i * (p + 1) = p * i + i := by rw [Int.mul_add, Int.mul_one, Int.mul_comm i p]
  have t10 : (2 * p + 1) * i = 2 * (p * i) + i := by
    rw [Int.add_mul, Int.one_mul]
    have c : 2 * p * i = 2 * (p * i) := by ac_rfl
    rw [c]
  have t11 : i * (2 * p + 1) = 2 * (p * i) + i := by
    rw [Int.mul_add, Int.mul_one]
    have c : i * (2 * p) = 2 * (p * i) := by ac_rfl
    rw [c]
  have t12 : (p + 1) * i = p * i + i := by rw [Int.add_mul, Int.one_mul]
  have lhs_e : (4 * p + 2 - i) * (p + 1 - i) =
      (4 * p + 2) * (p + 1) - (4 * p + 2) * i - i * (p + 1) + i * i := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have rhs_e : (2 * p + 1 - i) * (2 * p + 1 - i) =
      (2 * p + 1) * (2 * p + 1) - (2 * p + 1) * i - i * (2 * p + 1) + i * i := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [lhs_e, rhs_e, t6, t7, t8, t9, t10, t11, t12]; omega
