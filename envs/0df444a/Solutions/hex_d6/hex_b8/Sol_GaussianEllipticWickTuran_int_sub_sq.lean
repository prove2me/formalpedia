-- Prove2me | solution 1 for GaussianEllipticWickTuran.int_sub_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:59:14.087641+00:00
-- url     : https://prove2.me/submissions/82a3b557-0082-4cf3-a2fd-5f855efaf377

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_comm b a]
  omega
