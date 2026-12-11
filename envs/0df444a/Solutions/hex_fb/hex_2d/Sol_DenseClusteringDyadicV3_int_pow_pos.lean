-- Prove2me | solution 1 for DenseClusteringDyadicV3.int_pow_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:48:42.786991+00:00
-- url     : https://prove2.me/submissions/4d26f888-7f97-4251-a0a1-bf1c462f1f84

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution (x : Int) (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => rw [Int.pow_zero]; omega
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih hx
