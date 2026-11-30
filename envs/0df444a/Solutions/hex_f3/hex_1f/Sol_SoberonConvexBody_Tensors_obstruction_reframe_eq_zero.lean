-- Prove2me | solution 1 for SoberonConvexBody.Tensors.obstruction_reframe_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:40:16.578133+00:00
-- url     : https://prove2.me/submissions/822b2313-7f25-4e0f-967e-9ebce9d6fca3

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_6a.hex_81.Thm_SoberonConvexBody_Tensors_cubic_zero_of_obstruction_zero
import Theorems.hex_eb.hex_9b.Thm_SoberonConvexBody_Tensors_quartic_zero_of_obstruction_zero
import Theorems.hex_1c.hex_4f.Thm_SoberonConvexBody_Tensors_A_smul_1
import Theorems.hex_b9.hex_15.Thm_SoberonConvexBody_Tensors_A_smul_2
import Theorems.hex_c4.hex_6e.Thm_SoberonConvexBody_Tensors_A_smul_3
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_ab.hex_a3.Thm_SoberonConvexBody_Tensors_B_smul_1
import Theorems.hex_90.hex_36.Thm_SoberonConvexBody_Tensors_B_smul_2
import Theorems.hex_1f.hex_24.Thm_SoberonConvexBody_Tensors_B_smul_3
import Theorems.hex_02.hex_d3.Thm_SoberonConvexBody_Tensors_B_smul_4
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_41.hex_0f.Thm_SoberonConvexBody_Tensors_obstruction_eq_zero_iff
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply


attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_left
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_right
attribute [local simp] SoberonConvexBody.Tensors.norm_coordinateVector

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) (q : Fin 4 -> E4)
    (hz : obstruction tau q = 0) (p : Equiv.Perm (Fin 4)) (s : Fin 4 -> Real) :
    obstruction tau (reframe p s q) = 0 := by
  apply (obstruction_eq_zero_iff tau _).mpr
  have hc (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      A tau (reframe p s q i) (reframe p s q j) (reframe p s q k) = 0 := by
    have h := cubic_zero_of_obstruction_zero tau q hz (p i) (p j) (p k)
      (fun e => hij (p.injective e)) (fun e => hik (p.injective e))
      (fun e => hjk (p.injective e))
    simp [reframe, A_smul_1, A_smul_2, A_smul_3, h]
  have hb := quartic_zero_of_obstruction_zero tau q hz (p 0) (p 1) (p 2) (p 3)
    (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide))
  refine ⟨hc 1 2 3 (by decide) (by decide) (by decide),
    hc 0 2 3 (by decide) (by decide) (by decide),
    hc 0 1 3 (by decide) (by decide) (by decide),
    hc 0 1 2 (by decide) (by decide) (by decide), ?_⟩
  simp [reframe, B_smul_1, B_smul_2, B_smul_3, B_smul_4, hb]
end SoberonConvexBody.Tensors
