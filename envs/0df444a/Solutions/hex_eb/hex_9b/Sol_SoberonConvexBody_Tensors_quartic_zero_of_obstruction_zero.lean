-- Prove2me | solution 1 for SoberonConvexBody.Tensors.quartic_zero_of_obstruction_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:39:13.757688+00:00
-- url     : https://prove2.me/submissions/e1bcad3d-720c-4ea9-9fea-6eacb614b7a3

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Theorems.hex_9e.hex_b4.Thm_SoberonConvexBody_Tensors_B_swap_13
import Theorems.hex_ea.hex_ae.Thm_SoberonConvexBody_Tensors_B_swap_14
import Theorems.hex_a4.hex_3a.Thm_SoberonConvexBody_Tensors_B_swap_12
import Theorems.hex_4e.hex_f5.Thm_SoberonConvexBody_Tensors_B_swap_23
import Theorems.hex_60.hex_83.Thm_SoberonConvexBody_Tensors_B_swap_34
import Theorems.hex_41.hex_0f.Thm_SoberonConvexBody_Tensors_obstruction_eq_zero_iff


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) (q : Fin 4 -> E4)
    (hz : obstruction tau q = 0) (i j k l : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    B (q i) (q j) (q k) (q l) = 0 := by
  have hB := (obstruction_eq_zero_iff tau q).mp hz |>.2.2.2.2
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  all_goals first
    | contradiction
    | first
      | exact hB
      | (rw [B_swap_23]; exact hB)
      | (rw [B_swap_34]; exact hB)
      | (rw [B_swap_23, B_swap_34]; exact hB)
      | (rw [B_swap_34, B_swap_23]; exact hB)
      | (rw [B_swap_23, B_swap_34, B_swap_23]; exact hB)
    | (rw [B_swap_12]; first
      | exact hB
      | (rw [B_swap_23]; exact hB)
      | (rw [B_swap_34]; exact hB)
      | (rw [B_swap_23, B_swap_34]; exact hB)
      | (rw [B_swap_34, B_swap_23]; exact hB)
      | (rw [B_swap_23, B_swap_34, B_swap_23]; exact hB))
    | (rw [B_swap_13]; first
      | exact hB
      | (rw [B_swap_23]; exact hB)
      | (rw [B_swap_34]; exact hB)
      | (rw [B_swap_23, B_swap_34]; exact hB)
      | (rw [B_swap_34, B_swap_23]; exact hB)
      | (rw [B_swap_23, B_swap_34, B_swap_23]; exact hB))
    | (rw [B_swap_14]; first
      | exact hB
      | (rw [B_swap_23]; exact hB)
      | (rw [B_swap_34]; exact hB)
      | (rw [B_swap_23, B_swap_34]; exact hB)
      | (rw [B_swap_34, B_swap_23]; exact hB)
      | (rw [B_swap_23, B_swap_34, B_swap_23]; exact hB))
end SoberonConvexBody.Tensors
