-- Prove2me | Theorems.hex_43.hex_69.Thm_GlobalTheory_TranslFlat_transl_neg_transl
-- name    : GlobalTheory.TranslFlat.transl_neg_transl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:49:43.788442+00:00
-- url     : https://prove2.me/theorems/436940bc-ab49-49e6-9592-ef3f3178fb01
-- title:
--   Transl Flat: transl neg transl
-- statement:
--   The Transl Flat construction uses the transl neg transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationPreservesFlatForm.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationPreservesFlatForm.lean#L14-L16

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TranslFlat
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.TranslFlat.transl_neg_transl (τ : E → Matrix (Fin g) (Fin g) ℂ) (x : Fl g) (P : Pt E g) :
    transl τ (-x) (transl τ x P) = P := by sorry
