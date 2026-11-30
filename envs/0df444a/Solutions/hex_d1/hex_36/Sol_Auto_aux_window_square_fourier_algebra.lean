-- Prove2me | solution 1 for Auto.aux_window_square_fourier_algebra
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:35:47.46678+00:00
-- url     : https://prove2.me/submissions/ca35e76a-7e32-4505-a280-28d7aa99fb6b

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(A B C : ℂ)
    (hAB : A * B = B) (hBC : C ^ 2 + (1 - B) ^ 2 = 1) :
    (A - B) ^ 2 = A ^ 2 - C ^ 2 := by
  linear_combination (-2) * hAB + hBC
