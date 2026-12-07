-- Prove2me | Theorems.hex_2c.hex_dd.Thm_GlobalTheory_CompanionTheory_WeilSB_wsb
-- name    : GlobalTheory.CompanionTheory.WeilSB.wsb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:44.60654+00:00
-- url     : https://prove2.me/theorems/2cddd25b-e515-5e92-a5b5-5dbb126502fe
-- title:
--   Weil SB: wsb
-- statement:
--   The Weil SB construction uses the wsb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnstatedLocalWeilLemma.lean#L183-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnstatedLocalWeilLemma.lean#L183-L196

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

theorem GlobalTheory.CompanionTheory.WeilSB.wsb : Ad3.K.GL2LocalData.WSB := by sorry
