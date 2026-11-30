-- Prove2me | Theorems.hex_37.hex_c1.Thm_GlobalTheory_BlockReps_casVal_lt
-- name    : GlobalTheory.BlockReps.casVal_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:14:59.304693+00:00
-- url     : https://prove2.me/theorems/37c17d6b-6a02-530e-8c64-c8e2f852f634
-- title:
--   Block Reps: cas Val lt
-- statement:
--   The Block Reps construction uses the cas Val lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L170-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L170-L183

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

theorem GlobalTheory.BlockReps.casVal_lt {μ ν : Ix p q → ℚ} (hμ : ∀ a b, posC a b → ∃ k : ℕ, μ a - μ b = k)
    (hν : ∀ a b, posC a b → ∃ k : ℕ, ν a - ν b = k) (h : Below ν μ) : casVal ν < casVal μ := by sorry
