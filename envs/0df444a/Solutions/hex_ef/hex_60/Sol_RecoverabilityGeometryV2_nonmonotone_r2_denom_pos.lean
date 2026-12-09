-- Prove2me | solution 1 for RecoverabilityGeometryV2.nonmonotone_r2_denom_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:47:48.53116+00:00
-- url     : https://prove2.me/submissions/af7a09a8-eb56-4a9e-9535-3c1f514692b7

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ
import Theorems.hex_1b.hex_8c.Thm_RecoverabilityGeometryV2_int_sq_nonneg
import Theorems.hex_1c.hex_99.Thm_RecoverabilityGeometryV2_int_sub_sq

open RecoverabilityGeometryV2

theorem solution (a b : Int) (ha : a > b) (hb : b > 0) :
    4 * (a * a - a * b + b * b) > 0 := by
  have hdiff : 0 <= (a - b) * (a - b) := int_sq_nonneg (a - b)
  have hab : a * b > 0 := Int.mul_pos (by omega) hb
  have hsq : a * a - a * b + b * b = (a - b) * (a - b) + a * b := by
    rw [int_sub_sq a b]
    omega
  omega
