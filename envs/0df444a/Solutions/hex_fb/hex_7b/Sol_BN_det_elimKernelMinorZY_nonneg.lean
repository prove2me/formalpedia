-- Prove2me | solution 1 for BN.det_elimKernelMinorZY_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:24:39.610221+00:00
-- url     : https://prove2.me/submissions/fbb07118-7730-406b-9b98-6259060a0cd6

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
import Theorems.hex_40.hex_f2.Thm_BN_det_smul_row_col
import Theorems.hex_d0.hex_bf.Thm_BN_elimRowArg_monotone
import Theorems.hex_c4.hex_92.Thm_BN_elimColArg_monotone
import Theorems.hex_7c.hex_74.Thm_BN_elimKernelMinorZY_eq_scaled
import Theorems.hex_d1.hex_ca.Thm_BN_IsTotallyNonneg_det_submatrix_monotone
import Theorems.hex_9c.hex_1f.Thm_BN_isTotallyNonneg_truncatedSquare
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
theorem _root_.solution (t : Fin k → ℝ)
    (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    (xval : ℝ) (hx : 0 ≤ xval) {m : ℕ} {e : Fin m → Fin k}
    (he : Monotone e) {jidx : Fin k} (hj : ∀ i, e i ≤ jidx) :
    0 ≤ (elimKernelMinorZY t xval e jidx).det := by
  have hfun :
      elimKernelMinorZY t xval e jidx =
        of fun a b ↦
          (if a = Fin.last m then (1 : ℝ) else t (elimSnoc e jidx a) ^ 2) * (1 : ℝ) *
            truncatedSquare (elimRowArg t xval e jidx) (elimColArg t e jidx) a b := by
    ext a b
    simp [elimKernelMinorZY_eq_scaled t ht]
  rw [hfun, det_smul_row_col]
  refine mul_nonneg (mul_nonneg (prod_nonneg fun a _ ↦ ?_) (by simp)) ?_
  · split_ifs
    · exact zero_le_one
    · exact sq_nonneg _
  · exact (isTotallyNonneg_truncatedSquare
        (elimRowArg_monotone t ht hmono xval hx he hj)
        (elimColArg_monotone t hmono he hj)).det_submatrix_monotone
      monotone_id monotone_id
end BN
