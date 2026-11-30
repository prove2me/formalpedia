-- Prove2me | solution 2 for SoberonConvexBody.Tensors.QuantitativeFrame.inner_normalize_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:40:20.22613+00:00
-- url     : https://prove2.me/submissions/fb42ac2c-91fa-4013-865e-558530cf82cd

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open scoped BigOperators
open SoberonConvexBody.Tensors.QuantitativeFrame
namespace SoberonConvexBody.Tensors.QuantitativeFrame
theorem _root_.solution (v w : E4) (h : inner Real v w = 0) :
    inner Real (normalize v) w = 0 := by
  simp only [normalize, real_inner_smul_left, h, mul_zero]
end SoberonConvexBody.Tensors.QuantitativeFrame
