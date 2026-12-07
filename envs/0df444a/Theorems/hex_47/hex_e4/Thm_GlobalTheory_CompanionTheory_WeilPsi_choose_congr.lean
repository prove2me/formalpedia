-- Prove2me | Theorems.hex_47.hex_e4.Thm_GlobalTheory_CompanionTheory_WeilPsi_choose_congr
-- name    : GlobalTheory.CompanionTheory.WeilPsi.choose_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:23:22.288823+00:00
-- url     : https://prove2.me/theorems/47e43dfd-eec3-5494-91a0-c06fa12c909c
-- title:
--   Weil Psi: choose congr
-- statement:
--   The Weil Psi construction uses the choose congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilAdditiveCharacterHypothesis.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilAdditiveCharacterHypothesis.lean#L11-L14

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_1c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilAdditiveCharacterHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilPsi

theorem GlobalTheory.CompanionTheory.WeilPsi.choose_congr {α : Type*} {p q : α → Prop} (hpq : p = q) (hp : ∃ a, p a) (hq : ∃ a, q a) :
    hp.choose = hq.choose := by sorry
