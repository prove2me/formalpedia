-- Prove2me | solution 1 for SoberonConvexBody.Tensors.diagonal_unit_is_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:39:17.405925+00:00
-- url     : https://prove2.me/submissions/ed028faa-bb76-47f9-a515-2bb05638ee6b

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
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
theorem _root_.solution (x : E4) (lam : Real)
    (hx0 : x 0 = 0) (hn : norm x = 1)
    (h1 : (lam - 1) * x 1 = 0) (h2 : (lam - 2) * x 2 = 0)
    (h4 : (lam - 4) * x 3 = 0) :
    ∃ k : Fin 4, x = x k • coordinateVector k ∧ (x k)^2 = 1 := by
  have hnorm := EuclideanSpace.real_norm_sq_eq x
  rw [hn] at hnorm
  have hs : (x 1)^2 + (x 2)^2 + (x 3)^2 = 1 := by
    simpa [Fin.sum_univ_succ, hx0, add_assoc] using hnorm.symm
  rcases mul_eq_zero.mp h1 with hL1 | hX1 <;>
    rcases mul_eq_zero.mp h2 with hL2 | hX2 <;>
    rcases mul_eq_zero.mp h4 with hL4 | hX4
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · refine ⟨1, ?_, by nlinarith [hs, hX2, hX4]⟩
    ext i; fin_cases i <;> simp [coordinateVector, coordinateVector_apply, PiLp.smul_apply, hx0, hX2, hX4]
  · exfalso; linarith
  · refine ⟨2, ?_, by nlinarith [hs, hX1, hX4]⟩
    ext i; fin_cases i <;> simp [coordinateVector, coordinateVector_apply, PiLp.smul_apply, hx0, hX1, hX4]
  · refine ⟨3, ?_, by nlinarith [hs, hX1, hX2]⟩
    ext i; fin_cases i <;> simp [coordinateVector, coordinateVector_apply, PiLp.smul_apply, hx0, hX1, hX2]
  · exfalso; nlinarith [hs, hX1, hX2, hX4]
end SoberonConvexBody.Tensors
