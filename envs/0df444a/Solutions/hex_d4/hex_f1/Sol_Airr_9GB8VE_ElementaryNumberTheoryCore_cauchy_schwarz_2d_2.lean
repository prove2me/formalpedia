-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.cauchy_schwarz_2d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:03:22.600074+00:00
-- url     : https://prove2.me/submissions/c57ce053-cf9e-47d6-8a09-472e07a7f53f

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_25.hex_41.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_int_sq_nonneg

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) := by
  have hsq : 0 ≤ (a * d - b * c) * (a * d - b * c) := int_sq_nonneg (a * d - b * c)
  have hid : (a * a + b * b) * (c * c + d * d) - (a * c + b * d) * (a * c + b * d) =
      (a * d - b * c) * (a * d - b * c) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : a * a * (c * c) = a * c * (a * c) := by ac_rfl
    have e2 : b * b * (d * d) = b * d * (b * d) := by ac_rfl
    have e3 : a * a * (d * d) = a * d * (a * d) := by ac_rfl
    have e4 : b * b * (c * c) = b * c * (b * c) := by ac_rfl
    have e5 : a * c * (b * d) = a * d * (b * c) := by ac_rfl
    have e6 : b * d * (a * c) = a * d * (b * c) := by ac_rfl
    have e7 : b * c * (a * d) = a * d * (b * c) := by ac_rfl
    rw [e1, e2, e3, e4, e5, e6, e7]
    omega
  omega
