-- Prove2me | solution 1 for DualChowExtensions.evalP_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:12:46.450197+00:00
-- url     : https://prove2.me/submissions/1ed74f4b-d5d2-4ef6-856a-8b23df78db9e

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (x : Int) (p : List Int) :
    evalP x (polyNeg p) = -evalP x p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    change -a + x * evalP x (polyNeg as) = -(a + x * evalP x as)
    rw [ih, Int.mul_neg]
    omega
