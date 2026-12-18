-- Prove2me | Theorems.hex_31.hex_82.Thm_GlobalTheory_CompanionTheory_MuInertPlace_match_indep
-- name    : GlobalTheory.CompanionTheory.MuInertPlace.match_indep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:30:16.087887+00:00
-- url     : https://prove2.me/theorems/3182cd76-e4cc-55ff-afc9-dc568439a84b
-- title:
--   Mu Inert Place: match indep
-- statement:
--   The Mu Inert Place construction uses the match indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityInert.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityInert.lean#L17-L20

import Mathlib
import Definitions.hex_9b.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_SplitPlaceGeneratorPowers
import Definitions.hex_19.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MuInertPlace
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.MuInertPlace.match_indep {n a b : ℕ} {w : Pl E} (hw : ¬ IsSplitAt w) (μ μ' : (w.adicCompletion E)ˣ →* ℂˣ)
    (f : UL n w → ℂ) (φ : GLw a w × GLw b w → ℂ) : Match n a b w μ f φ ↔ Match n a b w μ' f φ := by sorry
