-- Prove2me | solution 1 for SoberonConvexBody.Tensors.B_add_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:59:50.653227+00:00
-- url     : https://prove2.me/submissions/0b573dd9-6384-4e33-b871-ca1ce0493e79

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution (w x y z v : E4) :
    B w x (y + v) z = B w x y z + B w x v z := by
  simp only [B, nForm, mForm, PiLp.add_apply]
  ring
end SoberonConvexBody.Tensors
