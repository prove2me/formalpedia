-- Prove2me | Theorems.hex_1d.hex_d8.Thm_GlobalTheory_BlockReps_casVal_of_ker
-- name    : GlobalTheory.BlockReps.casVal_of_ker
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:14:58.342055+00:00
-- url     : https://prove2.me/theorems/1dd8a8b9-b1b8-57a8-be1f-a118157701bb
-- title:
--   Block Reps: cas Val of ker
-- statement:
--   The Block Reps construction uses the cas Val of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L381-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L381-L392

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.TensorHW
noncomputable section
open GlobalTheory GlobalTheory.BlockReps
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {act : Mat p q →ₗ[ℂ] Module.End ℂ V}

theorem GlobalTheory.BlockReps.casVal_of_ker (hL : IsKLieAct act) {ν : Ix p q → ℚ} {w : V} (hw : IsHW act ν w) {c : ℚ} {n : ℕ}
    (h : w ∈ LinearMap.ker ((casK act - (c : ℂ) • 1) ^ n)) : casVal ν = c := by sorry
