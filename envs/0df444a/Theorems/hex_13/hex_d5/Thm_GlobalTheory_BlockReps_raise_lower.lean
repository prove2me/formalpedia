-- Prove2me | Theorems.hex_13.hex_d5.Thm_GlobalTheory_BlockReps_raise_lower
-- name    : GlobalTheory.BlockReps.raise_lower
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:28:12.130041+00:00
-- url     : https://prove2.me/theorems/13d52282-e0dd-59a0-8446-2cc976effbe5
-- title:
--   Block Reps: raise lower
-- statement:
--   The Block Reps construction uses the raise lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L120-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L120-L125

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

theorem GlobalTheory.BlockReps.raise_lower (hL : IsKLieAct act) {a b : Ix p q} (hab : posC a b) {κ : Ix p q → ℚ} {y : V}
    (hy : y ∈ wtSub act κ) :
    act (Eab a b) (act (Eab b a) y) =
      act (Eab b a) (act (Eab a b) y) + (((κ a : ℚ) : ℂ) - ((κ b : ℚ) : ℂ)) • y := by sorry
