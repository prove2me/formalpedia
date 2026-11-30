-- Prove2me | Theorems.hex_14.hex_30.Thm_GlobalTheory_Amp_NormGram_mem_pos
-- name    : GlobalTheory.Amp.NormGram.mem_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:17:08.313334+00:00
-- url     : https://prove2.me/theorems/143006f5-ed7a-56d7-8e84-e72929264984
-- title:
--   Norm Gram: mem pos
-- statement:
--   The Norm Gram construction uses the mem pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberNormalFormEqGramProjection.lean#L385-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberNormalFormEqGramProjection.lean#L385-L405

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberNormalFormEqGramProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.Rad
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NormGram
variable {k r : ℕ}

theorem GlobalTheory.Amp.NormGram.mem_pos (p : Fin (2 * r + k + 1) → ℂ) : p ∈ LinearMap.ker (Matrix.toLin' (Hpk k r - 1)) ↔
    rE k r p = rS k r p ∧ rW k r p (Fin.last k) = 0 := by sorry
