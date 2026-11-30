-- Prove2me | solution 1 for SoberonConvexBody.Tensors.zero_mem_tensorZeroNeighborhood
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:45:29.967304+00:00
-- url     : https://prove2.me/submissions/7225b6e1-20bd-4528-adf9-fbd3a0b52740

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Theorems.hex_44.hex_c1.Thm_SoberonConvexBody_Tensors_standardFrame_mem_tensorIdentityNeighborhood
import Theorems.hex_a1.hex_d5.Thm_SoberonConvexBody_Tensors_zero_can_be_reframed_to_standard


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
namespace SoberonConvexBody.Tensors
theorem _root_.solution (q : Fin 4 -> E4)
    (hq : IsONFrame q) (hz : obstruction 0 q = 0) : q ∈ tensorZeroNeighborhood := by
  obtain ⟨p, s, _, he⟩ := zero_can_be_reframed_to_standard q hq hz
  apply Set.mem_iUnion.mpr
  refine ⟨p, Set.mem_iUnion.mpr ⟨s, ?_⟩⟩
  change reframe p s q ∈ tensorIdentityNeighborhood
  rw [he]
  exact standardFrame_mem_tensorIdentityNeighborhood
end SoberonConvexBody.Tensors
