-- Prove2me | solution 1 for SoberonConvexBody.Tensors.IsONFrame.ext_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:36:36.280538+00:00
-- url     : https://prove2.me/submissions/00cbb56d-625e-4b91-9059-58ce81bd0d2b

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply


attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_left
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_right

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Tensors
namespace IsONFrame
theorem _root_.solution {q : Fin 4 -> E4} (hq : IsONFrame q)
    {x y : E4} (h : forall i, inner Real (q i) x = inner Real (q i) y) : x = y := by
  apply hq.toONBasis.repr.injective
  ext i
  simpa only [OrthonormalBasis.repr_apply_apply, IsONFrame.toONBasis_apply] using h i
end IsONFrame
end SoberonConvexBody.Tensors
