-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.unconditional_discriminant_certificate_at_13_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:11:53.905054+00:00
-- url     : https://prove2.me/submissions/f510801d-6d0c-4a72-83d0-50dd03fcb369

import Mathlib

theorem solution (N : Int) (hN : 5246 ≤ N) :
    let D : Int := 10000
    let B_sc : Int := 169 * D + 160 * N
    let fourAC_sc : Int := 43264 * N * (13 * N - 4 * D)
    B_sc ^ 2 < fourAC_sc := by
  intro D B_sc fourAC_sc
  simp only [D, B_sc, fourAC_sc]
  nlinarith [hN, mul_nonneg (by linarith : (0:Int) ≤ N - 5246) (by linarith : (0:Int) ≤ N - 5246)]
