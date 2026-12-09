-- Prove2me | solution 1 for RecoverabilityGeometryV2.nonmonotone_r2_gap_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:47:31.529923+00:00
-- url     : https://prove2.me/submissions/f93d316a-5ec6-44ff-87cd-4e46280e0cdf

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ
import Theorems.hex_1c.hex_99.Thm_RecoverabilityGeometryV2_int_sub_sq

open RecoverabilityGeometryV2

theorem solution (a b : Int) :
    3 * (4 * (a * a - a * b + b * b)) - 4 * (3 * ((a - b) * (a - b))) = 12 * (a * b) := by
  rw [int_sub_sq a b]
  omega
