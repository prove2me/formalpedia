-- Prove2me | solution 1 for BN.schurComplementEntry_eq_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:56:12.385325+00:00
-- url     : https://prove2.me/submissions/e2b41b62-554b-4812-844d-5c4a19500f47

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
import Theorems.hex_95.hex_77.Thm_BN_mul_inv_of_isUnit_real
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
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
open Finset
namespace BN
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (e : Fin r → n) (hU : IsUnit (A.submatrix e e))
    (i : Fin r) (j : n) :
    schurComplementEntry A e (e i) j = 0 := by
  have hmul := mul_inv_of_isUnit_real hU
  unfold schurComplementEntry
  have hdot :
      (fun k => A (e i) (e k)) ⬝ᵥ ((A.submatrix e e)⁻¹ *ᵥ fun k => A (e k) j) =
        ((A.submatrix e e) *ᵥ ((A.submatrix e e)⁻¹ *ᵥ fun k => A (e k) j)) i := by
    simp [mulVec, dotProduct, submatrix_apply]
  rw [hdot, mulVec_mulVec, hmul, one_mulVec]
  simp
end BN
