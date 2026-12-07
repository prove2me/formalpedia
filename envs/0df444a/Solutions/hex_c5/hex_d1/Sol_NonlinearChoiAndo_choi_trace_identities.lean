-- Prove2me | solution 1 for NonlinearChoiAndo.choi_trace_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:19:22.389238+00:00
-- url     : https://prove2.me/submissions/780b7a97-3541-488b-b84d-64bed958b2ad

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo in
theorem solution (n : Int) :
    n * (n + 1) + n * (n - 1) = 2 * (n * n) ∧
    n * (n + 1) - n * (n - 1) = 2 * n := by
  constructor
  · rw [Int.mul_add, Int.mul_sub, Int.mul_one]; omega
  · rw [Int.mul_add, Int.mul_sub, Int.mul_one]; omega
