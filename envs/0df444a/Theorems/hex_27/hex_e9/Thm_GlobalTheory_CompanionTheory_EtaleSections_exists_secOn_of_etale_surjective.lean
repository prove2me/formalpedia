-- Prove2me | Theorems.hex_27.hex_e9.Thm_GlobalTheory_CompanionTheory_EtaleSections_exists_secOn_of_etale_surjective
-- name    : GlobalTheory.CompanionTheory.EtaleSections.exists_secOn_of_etale_surjective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:58:21.415715+00:00
-- url     : https://prove2.me/theorems/27e916d4-910d-5f34-b0c2-2a68ddbc01fd
-- title:
--   Etale Sections: exists sec On of etale surjective
-- statement:
--   The Etale Sections construction uses the exists sec On of etale surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleSurjectiveLocalSection.lean#L29-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleSurjectiveLocalSection.lean#L29-L53

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_f1.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardEtaleLocalSection
import Definitions.hex_7d.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleSurjectiveLocalSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtaleSections

theorem GlobalTheory.CompanionTheory.EtaleSections.exists_secOn_of_etale_surjective : ∀ {S : Type} [CommRing S] , Aic S → Loc S →
    ∀ (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of S)), Etale f → Surjective f →
    ∀ m : Ideal S, m.IsMaximal → ∃ e : S, IsIdempotentElem e ∧ e ∉ m ∧ SecOn f e := by sorry
