-- Prove2me | solution 1 for BN.Xconfig_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:38:44.880449+00:00
-- url     : https://prove2.me/submissions/c89b0f90-e4e7-4d9b-a4c0-8839bb29f7dc

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_11.hex_2f.Thm_BN_Xconfig_eq_mul_transpose
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply


attribute [local simp] BN.z0_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.zVec_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.yVec_one

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    (Xconfig s t ρ x).PosSemidef := by
  rw [Xconfig_eq_mul_transpose]
  have h :=
    (PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef).mul_mul_conjTranspose_same
      (configMat s t ρ x)
  simpa [conjTranspose_eq_transpose_of_trivial] using h
end BN
