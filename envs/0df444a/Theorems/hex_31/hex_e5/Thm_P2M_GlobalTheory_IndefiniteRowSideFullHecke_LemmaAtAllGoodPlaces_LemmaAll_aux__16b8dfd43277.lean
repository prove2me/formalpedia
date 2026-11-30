-- Prove2me | Theorems.hex_31.hex_e5.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_LemmaAtAllGoodPlaces_LemmaAll_aux__16b8dfd43277
-- name    : P2M_GlobalTheory_IndefiniteRowSideFullHecke_LemmaAtAllGoodPlaces_LemmaAll_aux__16b8dfd43277
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:57:08.593663+00:00
-- url     : https://prove2.me/theorems/31e54a30-f319-43f5-8c26-7425552b6416
-- title:
--   P2 M Global Theory Indefinite Row Side Full Hecke Lemma At All Good Places Lemma All aux  16b8dfd43277: P2 M Global Theory Indefinite Row Side Full Hecke Lemma At All Good Places Lemma All aux  16b8df
-- statement:
--   The P2 M Global Theory Indefinite Row Side Full Hecke Lemma At All Good Places Lemma All aux  16b8dfd43277 construction uses the P2 M Global Theory Indefinite Row Side Full Hecke Lemma At All Good Places Lemma All aux  16b8dfd43277 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/ReadingAllLemmas.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/ReadingAllLemmas.lean#L95-L99

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_25.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ReadingAllLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LemmaAtAllGoodPlaces

theorem P2M_GlobalTheory_IndefiniteRowSideFullHecke_LemmaAtAllGoodPlaces_LemmaAll_aux__16b8dfd43277 {D : Formalism.BasicNotions.D7} {bkP : BlochKatoReduction.BK D} {E : IntegralHeckeForms.XD D} {N0 : D.ntw.Tw → ℕ}
    (h : LemmaAll D bkP E N0) : IntegralHeckeForms.aux₃ D bkP E N0 := by sorry

alias «GlobalTheory».«IndefiniteRowSideFullHecke».«LemmaAtAllGoodPlaces».«LemmaAll».«aux₃» := P2M_GlobalTheory_IndefiniteRowSideFullHecke_LemmaAtAllGoodPlaces_LemmaAll_aux__16b8dfd43277
