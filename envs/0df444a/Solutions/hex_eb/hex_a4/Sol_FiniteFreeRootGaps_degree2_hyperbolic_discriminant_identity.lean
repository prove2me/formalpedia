-- Prove2me | solution 1 for FiniteFreeRootGaps.degree2_hyperbolic_discriminant_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:14:51.618351+00:00
-- url     : https://prove2.me/submissions/ecf8ee8b-1fe0-42e9-a04c-1a4e56d2739f

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem solution (a b : Int) :
    ((1 + a) * (1 + b)) * ((1 + a) * (1 + b)) - 16 * (a * b) =
    (a - 1) * (a - 1) * ((b + 1) * (b + 1)) + 4 * a * ((b - 1) * (b - 1)) := by
  have ha1 : (1 + a) * (1 + a) = (a - 1) * (a - 1) + 4 * a := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have hb1 : (1 + b) * (1 + b) = (b - 1) * (b - 1) + 4 * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have hl : ((1 + a) * (1 + b)) * ((1 + a) * (1 + b)) =
            ((1 + a) * (1 + a)) * ((1 + b) * (1 + b)) := by ac_rfl
  have hb2 : (1 + b) * (1 + b) = (b + 1) * (b + 1) := by rw [Int.add_comm 1 b]
  have e : 4 * a * (4 * b) = 16 * (a * b) := by
    have : 4 * a * (4 * b) = (4 * 4) * (a * b) := by ac_rfl
    rw [this]; omega
  calc
    ((1 + a) * (1 + b)) * ((1 + a) * (1 + b)) - 16 * (a * b)
      = ((a - 1) * (a - 1) + 4 * a) * ((1 + b) * (1 + b)) - 16 * (a * b) := by rw [hl, ha1]
    _ = (a - 1) * (a - 1) * ((1 + b) * (1 + b)) + 4 * a * ((1 + b) * (1 + b)) - 16 * (a * b) := by
        rw [Int.add_mul]
    _ = (a - 1) * (a - 1) * ((b + 1) * (b + 1)) + 4 * a * ((b - 1) * (b - 1) + 4 * b) - 16 * (a * b) := by
        rw [hb2]; conv => lhs; arg 1; arg 2; rw [← hb2, hb1]
    _ = (a - 1) * (a - 1) * ((b + 1) * (b + 1)) + 4 * a * ((b - 1) * (b - 1)) := by
        rw [Int.mul_add (4 * a), e]; omega
