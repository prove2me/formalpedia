-- Prove2me | solution 1 for SoberonConvexBody.BallLocalization.leading_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:06:28.802899+00:00
-- url     : https://prove2.me/submissions/0a4566f4-1728-466e-af3f-6e140c814e1d

import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
import Definitions.hex_32.hex_05.Def_SoberonConvexBody_BallLocalization

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocalization
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal BallCompactness
namespace SoberonConvexBody.BallLocalization
theorem _root_.solution (w a y b r m : Real)
    (hm : 0 ≤ m) (ha : m/2 ≤ a)
    (hw : |w| ≤ b) (he : |w-a*y| ≤ r) :
    m*|y| ≤ 2*b+2*r := by
  have ha0 : 0 ≤ a := by linarith
  have ht : |a*y| ≤ |w-a*y|+|w| := by
    have hid : a*y = -(w-a*y)+w := by ring
    conv_lhs => rw [hid]
    have h1 := abs_add_le (-(w-a*y)) w
    rw [abs_neg] at h1
    exact h1
  rw [abs_mul,abs_of_nonneg ha0] at ht
  have hm' := mul_le_mul_of_nonneg_right ha (abs_nonneg y)
  linarith
end SoberonConvexBody.BallLocalization
