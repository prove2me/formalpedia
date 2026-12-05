-- Prove2me | Theorems.hex_3f.hex_96.Thm_GlobalTheory_UnitaryTrick_position_wedge
-- name    : GlobalTheory.UnitaryTrick.position_wedge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:48:55.73638+00:00
-- url     : https://prove2.me/theorems/3f9645bb-a189-5386-a415-56b2b6a6d10e
-- title:
--   Unitary Trick: position wedge
-- statement:
--   The Unitary Trick construction uses the position wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L155-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L155-L174

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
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
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

theorem GlobalTheory.UnitaryTrick.position_wedge (ι : K → I) (hι : Function.Injective ι) (Z : Matrix I I ℂ)
    (hZ : ∀ x l, x ∉ Set.range ι → Z x (ι l) = 0) :
    (∑ i : K, intersection_update_fsHerm_neg_one i) Z *ᵥ wedge ι = (∑ l, Z (ι l) (ι l)) • wedge ι := by sorry
