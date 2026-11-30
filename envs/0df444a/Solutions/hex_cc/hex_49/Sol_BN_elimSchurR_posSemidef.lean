-- Prove2me | solution 1 for BN.elimSchurR_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:13:45.46533+00:00
-- url     : https://prove2.me/submissions/e38d244f-15cc-4cf8-a0c5-d98bb805b887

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
import Theorems.hex_f3.hex_c9.Thm_BN_elimEE_posDef
import Theorems.hex_29.hex_02.Thm_BN_elimTE_eq_conjTranspose
import Theorems.hex_bb.hex_3d.Thm_BN_M_submatrix_sumElim
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
import Theorems.hex_80.hex_6b.Thm_BN_M_posSemidef
import Theorems.hex_c1.hex_04.Thm_BN_Xconfig_posSemidef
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
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    (hx : ∀ j, 0 ≤ x j) :
    (elimSchurR s t ρ x).PosSemidef := by
  have hE := elimEE_posDef s t ρ x hs ht hρ hx
  have hblk := M_submatrix_sumElim s t ρ x
  have hPSD :=
    (M_posSemidef (Xconfig_posSemidef s t ρ x)).submatrix
      (Sum.elim (elimEEmbed (p := p)) (elimT (k := k)))
  rw [hblk, elimTE_eq_conjTranspose] at hPSD
  letI := hE.isUnit.invertible
  simpa [elimSchurR, elimTE_eq_conjTranspose] using
    (PosDef.fromBlocks₁₁ (elimET s t ρ x) (elimTT s t ρ x) hE).1 hPSD
end BN
