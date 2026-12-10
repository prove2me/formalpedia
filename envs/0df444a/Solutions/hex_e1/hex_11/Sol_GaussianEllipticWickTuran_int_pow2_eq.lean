-- Prove2me | solution 1 for GaussianEllipticWickTuran.int_pow2_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:59:02.776959+00:00
-- url     : https://prove2.me/submissions/3730ef2f-a310-4785-a442-9ac4153d54ab

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution (x : Int) : x ^ 2 = x * x := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
