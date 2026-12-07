-- Prove2me | Theorems.hex_1a.hex_4c.Thm_GlobalTheory_CompanionTheory_WeilSB_sb_mul
-- name    : GlobalTheory.CompanionTheory.WeilSB.sb_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:23:25.487403+00:00
-- url     : https://prove2.me/theorems/1a4c63dd-8172-5eb3-9130-52a47d5f1b7e
-- title:
--   Weil SB: sb mul
-- statement:
--   The Weil SB construction uses the sb mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnstatedLocalWeilLemma.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnstatedLocalWeilLemma.lean#L48-L50

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSB
variable {E : Type} [TopologicalSpace E]

theorem GlobalTheory.CompanionTheory.WeilSB.sb_mul {f H : E → ℂ} (hf : IsLocallyConstant f) (hH : H ∈ SBE E) :
    (fun z => f z * H z) ∈ SBE E := by sorry
