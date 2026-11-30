-- Prove2me | solution 1 for SoberonConvexBody.Tensors.IsONFrame.toIsometry_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:06:39.181051+00:00
-- url     : https://prove2.me/submissions/c833bf10-4e54-457f-801f-897448ff9ab3

import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero


attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
namespace IsONFrame
theorem _root_.solution {q : Fin 4 -> E4}
    (hq : IsONFrame q) (x : E4) :
    hq.toIsometry x = linearCombination4 q (x 0) (x 1) (x 2) (x 3) := by
  have h := hq.toONBasis.sum_repr_symm x
  simpa [IsONFrame.toIsometry, linearCombination4, Fin.sum_univ_succ,
    add_assoc] using h.symm
end IsONFrame
end SoberonConvexBody.Tensors
