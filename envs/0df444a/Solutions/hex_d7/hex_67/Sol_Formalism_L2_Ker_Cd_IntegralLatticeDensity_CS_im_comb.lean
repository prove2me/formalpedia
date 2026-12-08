-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.CS.im_comb
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T18:02:21.506668+00:00
-- url     : https://prove2.me/submissions/e0bd734f-f89f-421b-86d5-0b7959a9be83

import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem solution (w1 w2 : ℂ) (m1 n1 m2 n2 : ℤ) :
    (starRingEnd ℂ ((m1 : ℂ) * w1 + (n1 : ℂ) * w2) * ((m2 : ℂ) * w1 + (n2 : ℂ) * w2)).im =
      ((m1 * n2 - n1 * m2 : ℤ) : ℝ) * (starRingEnd ℂ w1 * w2).im := by
  simp [Complex.mul_re, Complex.mul_im]
  ring
