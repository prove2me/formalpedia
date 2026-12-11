-- Prove2me | solution 1 for DualChowExtensions.evalP_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:13:19.802283+00:00
-- url     : https://prove2.me/submissions/f4c5d9d5-dbe6-44fa-a226-763ad0aa8b6c

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (x c : Int) (p : List Int) :
    evalP x (polyScale c p) = c * evalP x p := by
  induction p with
  | nil =>
    change 0 = c * 0
    exact (Int.mul_zero c).symm
  | cons a as ih =>
    change c * a + x * evalP x (polyScale c as) = c * (a + x * evalP x as)
    rw [ih, Int.mul_add, Int.mul_left_comm x c (evalP x as)]
