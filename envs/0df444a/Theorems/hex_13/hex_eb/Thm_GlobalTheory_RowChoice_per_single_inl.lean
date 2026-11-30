-- Prove2me | Theorems.hex_13.hex_eb.Thm_GlobalTheory_RowChoice_per_single_inl
-- name    : GlobalTheory.RowChoice.per_single_inl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:14.761824+00:00
-- url     : https://prove2.me/theorems/13eb13dd-4a0d-4d99-8293-a6b7e96ff9f6
-- title:
--   Row Choice: per single inl
-- statement:
--   The Row Choice construction uses the per single inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodCharacterUniformlyAwayFromOne.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodCharacterUniformlyAwayFromOne.lean#L9-L13

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_47.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterUniformlyAwayFromOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RowChoice

theorem GlobalTheory.RowChoice.per_single_inl {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g) :
    per τ (Pi.single (Sum.inl k) (1 : ℝ)) = fun j => τ k j := by sorry
