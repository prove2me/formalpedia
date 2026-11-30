-- Prove2me | solution 1 for SoberonConvexBody.Tensors.B_swap_14
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:37:22.444729+00:00
-- url     : https://prove2.me/submissions/77c1fe54-cc6b-4f9a-a5af-1a590fef745c

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Theorems.hex_a4.hex_3a.Thm_SoberonConvexBody_Tensors_B_swap_12
import Theorems.hex_4e.hex_f5.Thm_SoberonConvexBody_Tensors_B_swap_23
import Theorems.hex_60.hex_83.Thm_SoberonConvexBody_Tensors_B_swap_34


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Tensors
theorem _root_.solution (w x y z : E4) : B w x y z = B z x y w := by
  rw [B_swap_12, B_swap_23, B_swap_34, B_swap_23, B_swap_12]
end SoberonConvexBody.Tensors
