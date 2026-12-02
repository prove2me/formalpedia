-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.expNegMulLtOneV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:22:34.305946+00:00
-- url     : https://prove2.me/submissions/c38c6c96-f26d-43be-917a-0e5d4c3eeee4

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
theorem solution (q s : Real) (hq : 0 < q) (hs : 0 < s) : Real.exp (-q * s) < 1 := by
  have hpos : 0 < q * s := mul_pos hq hs
  have hneg : -q * s < 0 := by
    rw [neg_mul]
    linarith
  exact Real.exp_lt_one_iff.mpr hneg
