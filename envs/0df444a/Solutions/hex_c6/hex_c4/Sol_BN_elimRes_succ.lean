-- Prove2me | solution 1 for BN.elimRes_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:08:08.781711+00:00
-- url     : https://prove2.me/submissions/ddac5bf1-771b-4788-8362-77f6bb03ba1f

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
import Theorems.hex_72.hex_85.Thm_BN_castLE_proof_irrel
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
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    {m : ℕ} (hm : m + 1 ≤ k) (α : ConfigIdx k p) :
    elimRes s t ρ x ⟨m, Nat.lt_of_succ_le hm⟩ α =
      elimColZLead s t ρ x hm α (Fin.last m) -
        elimColZLead s t ρ x (Nat.le_of_succ_le hm) α ⬝ᵥ
          (elimZLead s t ρ x (Nat.le_of_succ_le hm))⁻¹ *ᵥ
            fun i => elimZLead s t ρ x hm i.castSucc (Fin.last m) := by
  have hcast : Fin.castLE (Nat.le_of_lt (⟨m, Nat.lt_of_succ_le hm⟩ : Fin k).isLt) =
      Fin.castLE (Nat.le_of_succ_le hm) :=
    castLE_proof_irrel _ _
  have hcomp : Fin.castLE (Nat.le_of_succ_le hm) =
      Fin.castLE hm ∘ Fin.castSucc :=
    funext fun _ => Fin.ext rfl
  have he :
      idxZ (p := p) ∘ Fin.castLE (Nat.le_of_lt (⟨m, Nat.lt_of_succ_le hm⟩ : Fin k).isLt) =
        idxZ (p := p) ∘ Fin.castLE hm ∘ Fin.castSucc := by
    rw [hcast, hcomp]
  have hlast : Fin.castLE hm (Fin.last m) = ⟨m, Nat.lt_of_succ_le hm⟩ :=
    Fin.ext (by simp)
  have h1 : M (Xconfig s t ρ x) α (idxZ ⟨m, Nat.lt_of_succ_le hm⟩) =
      elimColZLead s t ρ x hm α (Fin.last m) := by
    simp [elimColZLead, hlast]
  have h2 :
      (fun i => M (Xconfig s t ρ x) α
        ((idxZ (p := p) ∘ Fin.castLE hm ∘ Fin.castSucc) i)) =
        elimColZLead s t ρ x (Nat.le_of_succ_le hm) α := by
    funext i
    simp [elimColZLead]
  have h3 :
      (M (Xconfig s t ρ x)).submatrix
          (idxZ (p := p) ∘ Fin.castLE hm ∘ Fin.castSucc)
          (idxZ (p := p) ∘ Fin.castLE hm ∘ Fin.castSucc) =
        elimZLead s t ρ x (Nat.le_of_succ_le hm) := by
    ext i j
    simp [elimZLead, submatrix_apply]
  have h4 :
      (fun i =>
        M (Xconfig s t ρ x)
          ((idxZ (p := p) ∘ Fin.castLE hm ∘ Fin.castSucc) i)
          (idxZ ⟨m, Nat.lt_of_succ_le hm⟩)) =
        fun i => elimZLead s t ρ x hm i.castSucc (Fin.last m) := by
    funext i
    simp [elimZLead, submatrix_apply, hlast]
  simp only [elimRes, schurComplementEntry]
  rw [he, h1, h2, h3, h4]
end BN
