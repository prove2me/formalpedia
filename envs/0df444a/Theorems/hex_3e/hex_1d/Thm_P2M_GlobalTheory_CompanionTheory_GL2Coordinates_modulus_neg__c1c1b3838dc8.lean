-- Prove2me | Theorems.hex_3e.hex_1d.Thm_P2M_GlobalTheory_CompanionTheory_GL2Coordinates_modulus_neg__c1c1b3838dc8
-- name    : P2M_GlobalTheory_CompanionTheory_GL2Coordinates_modulus_neg__c1c1b3838dc8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:34:58.371146+00:00
-- url     : https://prove2.me/theorems/3e1d5199-6eda-5d42-a13a-f71910f9e850
-- title:
--   P2 M Global Theory Companion Theory GL2 Coordinates modulus neg  c1c1b3838dc8: P2 M Global Theory Companion Theory GL2 Coordinates modulus neg  c1c1b3838dc8
-- statement:
--   The P2 M Global Theory Companion Theory GL2 Coordinates modulus neg  c1c1b3838dc8 construction uses the P2 M Global Theory Companion Theory GL2 Coordinates modulus neg  c1c1b3838dc8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L16-L22

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Coordinates
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem P2M_GlobalTheory_CompanionTheory_GL2Coordinates_modulus_neg__c1c1b3838dc8 (x : F) : modulus (-x) = modulus x := by sorry

alias «GlobalTheory».«CompanionTheory».«GL2Coordinates».«modulus_neg'» := P2M_GlobalTheory_CompanionTheory_GL2Coordinates_modulus_neg__c1c1b3838dc8
