-- Prove2me | solution 1 for GlobalTheory.UnitaryTrick.hasModel_initial
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:43:05.010274+00:00
-- url     : https://prove2.me/submissions/5f8f9dfe-3dae-48ed-bae7-368af40f2866

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
import Theorems.hex_80.hex_7e.Thm_GlobalTheory_BlockReps_posC_ne
import Theorems.hex_c6.hex_ce.Thm_GlobalTheory_UnitaryTrick_position_conjTranspose
import Theorems.hex_08.hex_83.Thm_GlobalTheory_UnitaryTrick_position_lie
import Theorems.hex_3f.hex_96.Thm_GlobalTheory_UnitaryTrick_position_wedge
import Theorems.hex_7b.hex_72.Thm_GlobalTheory_UnitaryTrick_wedge_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
open GlobalTheory GlobalTheory.UnitaryTrick
variable {R S : ℕ}
theorem solution (P : Ix R S → Prop) [DecidablePred P] (hP : ∀ a b, posC a b → P b → P a) :
    HasModel fun x => if P x then 1 else 0 := by
  have hι : Function.Injective (Subtype.val : {x // P x} → Ix R S) := Subtype.val_injective
  refine ⟨{x // P x} → Ix R S, inferInstance, inferInstance, ∑ i, intersection_update_fsHerm_neg_one i, wedge Subtype.val,
    fun A B _ _ => position_lie A B, fun a b => ?_, wedge_ne_zero _ hι, fun a => ?_, fun a b hab => ?_⟩
  · simp [conjTranspose_sum, position_conjTranspose, Eab]
  · rw [position_wedge _ hι]
    · congr 1
      by_cases ha : P a
      · rw [Finset.sum_eq_single ⟨a, ha⟩]
        · simp [Eab, ha]
        · intro l _ hl
          have : a ≠ l := fun h => hl (Subtype.ext h.symm)
          simp [Eab, single_apply, this]
        · simp
      · simp only [ha, if_false, Rat.cast_zero]
        refine Finset.sum_eq_zero fun l _ => ?_
        have : a ≠ l := fun h => ha (h ▸ l.2)
        simp [Eab, single_apply, this]
    · intro x l hx
      rw [Eab, single_apply, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hx ⟨l, rfl⟩
  · rw [position_wedge _ hι]
    · rw [Finset.sum_eq_zero, zero_smul]
      intro l _
      rw [Eab, single_apply, if_neg]
      rintro ⟨rfl, h⟩
      exact posC_ne hab h.symm
    · intro x l hx
      rw [Eab, single_apply, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hx ⟨⟨a, hP _ _ hab l.2⟩, rfl⟩
