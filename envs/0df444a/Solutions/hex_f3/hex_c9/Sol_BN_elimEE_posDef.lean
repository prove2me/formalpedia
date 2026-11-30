-- Prove2me | solution 1 for BN.elimEE_posDef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:07:26.385523+00:00
-- url     : https://prove2.me/submissions/839f5c93-70a9-47d8-b9c2-55d88e2fa1a7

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
import Theorems.hex_52.hex_01.Thm_BN_MX_zBlock_posDef
import Theorems.hex_dc.hex_83.Thm_BN_elimEE_isHermitian
import Theorems.hex_17.hex_a4.Thm_BN_elimEE_quad
import Theorems.hex_d8.hex_bd.Thm_BN_IsCompletelyPositive_posSemidef
import Theorems.hex_ab.hex_8c.Thm_BN_IsTotallyNonneg_apply
import Theorems.hex_7d.hex_25.Thm_BN_MX_z0_z0_pos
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
    (elimEE s t ρ x).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (elimEE_isHermitian s t ρ x) fun v hv => ?_
  have hstar : star v = v := funext fun _ => star_trivial _
  rw [hstar, elimEE_quad]
  have hZ := MX_zBlock_posDef s t ρ x hs ht hρ
  have h00 := MX_z0_z0_pos s t ρ x hs hx
  have hZnn :=
    (posSemidef_iff_dotProduct_mulVec.mp hZ.posSemidef).2 (fun i => v (some i))
  have hstarZ : star (fun i : Fin k => v (some i)) = fun i => v (some i) :=
    funext fun _ => star_trivial _
  rw [hstarZ] at hZnn
  rcases eq_or_ne (v none) 0 with hv0 | hvn
  · have hsome : (fun i : Fin k => v (some i)) ≠ 0 := by
      intro h
      apply hv
      funext a
      cases a with
      | none => exact hv0
      | some i => exact congrFun h i
    have hpos := hZ.dotProduct_mulVec_pos hsome
    simp [hv0] at hpos ⊢
    simpa [hstarZ] using hpos
  · nlinarith [sq_pos_of_ne_zero hvn, h00, hZnn]
end BN
