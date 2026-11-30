-- Prove2me | solution 1 for BN.zKron_mul_transpose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:22:13.443533+00:00
-- url     : https://prove2.me/submissions/2b8ea566-aa8a-46ca-9c2d-9040fccad646

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero



set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) :
    (of fun i h : Fin k ↦ (zVec s t i ⬝ᵥ zVec s t h) ^ 2) =
      zKron s t * (zKron s t)ᵀ := by
  ext i h
  calc
    (of fun i h ↦ (zVec s t i ⬝ᵥ zVec s t h) ^ 2) i h =
        (zVec s t i ⬝ᵥ zVec s t h) ^ 2 :=
      rfl
    _ = (∑ a, zVec s t i a * zVec s t h a) *
          (∑ b, zVec s t i b * zVec s t h b) := by
      simp [dotProduct, pow_two]
    _ = ∑ a, ∑ b,
          (zVec s t i a * zVec s t h a) * (zVec s t i b * zVec s t h b) := by
      rw [Finset.sum_mul_sum]
    _ = ∑ a, ∑ b,
          zVec s t i a * zVec s t i b * zVec s t h a * zVec s t h b := by
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      ring
    _ = ∑ p : Fin 2 × Fin 2, zKron s t i p * zKron s t h p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      simp [zKron]
      ring
    _ = (zKron s t * (zKron s t)ᵀ) i h := by
      simp [mul_apply, transpose_apply]
end BN
