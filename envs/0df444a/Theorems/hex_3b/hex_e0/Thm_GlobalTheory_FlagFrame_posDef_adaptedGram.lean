-- Prove2me | Theorems.hex_3b.hex_e0.Thm_GlobalTheory_FlagFrame_posDef_adaptedGram
-- name    : GlobalTheory.FlagFrame.posDef_adaptedGram
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:00:10.598222+00:00
-- url     : https://prove2.me/theorems/3be0b86c-e76c-5f61-ad1f-3e314803d593
-- title:
--   Flag Frame: pos Def adapted Gram
-- statement:
--   The Flag Frame construction uses the pos Def adapted Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L108-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L108-L117

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}

theorem GlobalTheory.FlagFrame.posDef_adaptedGram {U : Set (ι → ℂ)} {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {Y : Set E} {π : E → ι → ℂ} {A : E → Matrix (Fin n) (Fin n) ℂ}
    (hH : IsPosFrame U H) (hA : IsFlagFamily Y U π A) {y : E} (hy : y ∈ Y) :
    (adaptedGram H π A y).PosDef := by sorry
