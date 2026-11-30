-- Prove2me | Theorems.hex_06.hex_f0.Thm_GlobalTheory_CompanionTheory_OntoForms_exists_module
-- name    : GlobalTheory.CompanionTheory.OntoForms.exists_module
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:44:21.824144+00:00
-- url     : https://prove2.me/theorems/06f01a6e-49d2-510d-8a3f-34e165669dd8
-- title:
--   Onto Forms: exists module
-- statement:
--   The Onto Forms construction uses the exists module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L59-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L59-L90

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoForms
open exteriorPower

theorem GlobalTheory.CompanionTheory.OntoForms.exists_module {R S Q : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (hs : Function.Surjective (algebraMap R S)) [AddCommGroup Q] [Module R Q]
    (hI : ∀ c : R, algebraMap R S c = 0 → ∀ q : Q, c • q = 0) :
    ∃ inst : Module S Q, ∀ (c : R) (q : Q), inst.toSMul.smul (algebraMap R S c) q = c • q := by sorry
