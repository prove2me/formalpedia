-- Prove2me | solution 1 for SoberonConvexBody.Tensors.mForm_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:35:26.754369+00:00
-- url     : https://prove2.me/submissions/c52cb201-2a72-41ef-94c5-b9d0fc61b748

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Tensors
theorem _root_.solution (x y : E4) : mForm x y = mForm y x := by
  unfold mForm
  ring
end SoberonConvexBody.Tensors
