-- Prove2me | solution 1 for BN.elimGramZLead_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:25:49.734243+00:00
-- url     : https://prove2.me/submissions/35684679-281d-49ee-9ae8-b883a0fbc308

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
import Theorems.hex_97.hex_29.Thm_BN_elimGramZLead_succ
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
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j) :
    ∀ (m : ℕ) (hm : m ≤ k),
      elimGramZLead s t ρ x hm =
        ∑ j : Fin m,
          (1 / elimPivot s t ρ x (Fin.castLE hm j)) •
            vecMulVec (elimRes s t ρ x (Fin.castLE hm j))
              (elimRes s t ρ x (Fin.castLE hm j)) := by
  intro m
  induction m with
  | zero =>
    intro hm
    ext α β
    simp [elimGramZLead, elimColZLead, dotProduct, mulVec]
  | succ m ih =>
    intro hm
    have hm' : m ≤ k := Nat.le_of_succ_le hm
    have hcastj : ∀ j : Fin m, Fin.castLE hm j.castSucc = Fin.castLE hm' j :=
      fun j => Fin.ext (by simp)
    have hlast : Fin.castLE hm (Fin.last m) = ⟨m, Nat.lt_of_succ_le hm⟩ :=
      Fin.ext (by simp)
    simp [elimGramZLead_succ s t ρ x hs ht hρ hm, ih hm', Fin.sum_univ_castSucc,
      hcastj, hlast]
end BN
