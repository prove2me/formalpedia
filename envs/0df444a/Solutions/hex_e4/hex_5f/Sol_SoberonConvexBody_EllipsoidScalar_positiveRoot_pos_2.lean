-- Prove2me | solution 2 for SoberonConvexBody.EllipsoidScalar.positiveRoot_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:31:59.220395+00:00
-- url     : https://prove2.me/submissions/90d7baf9-a827-4d19-9efd-fa5d560fad54

import Mathlib
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Theorems.hex_77.hex_0f.Thm_SoberonConvexBody_EllipsoidScalar_sqrt_discriminant_gt_abs

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.EllipsoidScalar
namespace SoberonConvexBody.EllipsoidScalar
theorem _root_.solution (a b c : Real) (ha : 0 < a) (hc : c < 1) :
    0 < positiveRoot a b c := by
  have h := sqrt_discriminant_gt_abs a b c ha hc
  have hb := le_abs_self b
  exact div_pos (by linarith) ha
end SoberonConvexBody.EllipsoidScalar
