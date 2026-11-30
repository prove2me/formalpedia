-- Prove2me | solution 1 for BN.elimRowArg_monotone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:43:42.517967+00:00
-- url     : https://prove2.me/submissions/afb3691a-028f-4836-a846-3756b0a8eb4b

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
import Theorems.hex_72.hex_a5.Thm_BN_neg_one_div_le_neg_one_div
import Theorems.hex_09.hex_1b.Thm_BN_neg_one_div_le_of_nonneg
import Theorems.hex_bb.hex_3d.Thm_BN_elimSnoc_monotone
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
theorem _root_.solution (t : Fin k → ℝ) (ht : ∀ i, 0 < t i) (hmono : Monotone t)
    (xval : ℝ) (hx : 0 ≤ xval) {m : ℕ} {e : Fin m → Fin k} (he : Monotone e)
    {jidx : Fin k} (hj : ∀ i, e i ≤ jidx) :
    Monotone (elimRowArg t xval e jidx) := by
  intro a b hab
  by_cases hb : b = Fin.last m
  · subst hb
    by_cases ha : a = Fin.last m
    · subst ha
      simp [elimRowArg]
    · simp [elimRowArg, ha]
      exact neg_one_div_le_of_nonneg (ht _) hx
  · have ha : a ≠ Fin.last m := fun h ↦
      hb (le_antisymm (Fin.le_last b) (h ▸ hab))
    simp [elimRowArg, ha, hb]
    exact neg_one_div_le_neg_one_div (ht _) (ht _)
      (hmono (elimSnoc_monotone he hj hab))
end BN
