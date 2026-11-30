-- Prove2me | Theorems.hex_42.hex_df.Thm_GlobalTheory_AnPer_Charts_tsze_expand_fst_snd
-- name    : GlobalTheory.AnPer.Charts.tsze_expand_fst_snd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:39:44.583818+00:00
-- url     : https://prove2.me/theorems/42dff5e5-d4e7-5435-b989-c450add5050d
-- title:
--   Charts: tsze expand fst snd
-- statement:
--   The Charts construction uses the tsze expand fst snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJetMorphismExtendingTranslation.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJetMorphismExtendingTranslation.lean#L14-L20

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_61.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJetExtensionSquareZeroStatement
import Definitions.hex_5e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJetMorphismExtendingTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.Charts

theorem GlobalTheory.AnPer.Charts.tsze_expand_fst_snd {g : ℕ} {O : Type} [CommRing O] (h : O) (v : Fin g → O) :
    (TrivSqZeroExt.inl h + ∑ a, TrivSqZeroExt.inl (v a) * TrivSqZeroExt.inr (Pi.single a (1 : O)) :
        TrivSqZeroExt O (Fin g → O)).fst = h ∧
    ∀ b, (TrivSqZeroExt.inl h + ∑ a, TrivSqZeroExt.inl (v a) * TrivSqZeroExt.inr (Pi.single a (1 : O)) :
        TrivSqZeroExt O (Fin g → O)).snd b = v b := by sorry
