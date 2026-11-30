-- Prove2me | solution 1 for BN.elimSnoc_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:29:13.671133+00:00
-- url     : https://prove2.me/submissions/c932e131-77ab-46fe-b480-9eca598f90bb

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
import Theorems.hex_59.hex_a4.Thm_BN_elimSnoc_last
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
theorem _root_.solution {m : ℕ} {e : Fin m → Fin k}
    (he : e.Injective) {zα zj : Fin k} (hzα : zα ∉ Set.range e) (hzj : zj ∉ Set.range e)
    {a b : Fin m.succ} :
    elimSnoc e zα a = elimSnoc e zj b ↔ a = b ∧ (a = Fin.last m → zα = zj) := by
  constructor
  · intro h
    by_cases ha : a = Fin.last m
    · by_cases hb : b = Fin.last m
      · subst ha; subst hb
        simp only [elimSnoc_last] at h
        exact ⟨rfl, fun _ ↦ h⟩
      · subst ha
        have hb' : elimSnoc e zj b = e (b.castPred hb) := by simp [elimSnoc, hb]
        rw [elimSnoc_last, hb'] at h
        exact (hzα ⟨b.castPred hb, h.symm⟩).elim
    · by_cases hb : b = Fin.last m
      · subst hb
        have ha' : elimSnoc e zα a = e (a.castPred ha) := by simp [elimSnoc, ha]
        rw [ha', elimSnoc_last] at h
        exact (hzj ⟨a.castPred ha, h⟩).elim
      · have ha' : elimSnoc e zα a = e (a.castPred ha) := by simp [elimSnoc, ha]
        have hb' : elimSnoc e zj b = e (b.castPred hb) := by simp [elimSnoc, hb]
        rw [ha', hb'] at h
        have hab' : a.castPred ha = b.castPred hb := he h
        have hab : a = b := by
          rw [← Fin.castSucc_castPred a ha, ← Fin.castSucc_castPred b hb, hab']
        exact ⟨hab, fun hlast ↦ (ha hlast).elim⟩
  · rintro ⟨hab, hz⟩
    subst hab
    by_cases ha : a = Fin.last m
    · subst ha
      simp [elimSnoc, hz rfl]
    · simp [elimSnoc, ha]
end BN
