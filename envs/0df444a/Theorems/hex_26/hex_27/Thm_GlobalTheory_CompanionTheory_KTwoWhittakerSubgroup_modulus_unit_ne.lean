-- Prove2me | Theorems.hex_26.hex_27.Thm_GlobalTheory_CompanionTheory_KTwoWhittakerSubgroup_modulus_unit_ne
-- name    : GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup.modulus_unit_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:43.540301+00:00
-- url     : https://prove2.me/theorems/2627742f-2853-5d0c-97ca-8da9c88f5d00
-- title:
--   KTwo Whittaker Subgroup: modulus unit ne
-- statement:
--   The KTwo Whittaker Subgroup construction uses the modulus unit ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetThreePointsEqExpansion.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetThreePointsEqExpansion.lean#L48-L50

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup
open scoped NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup.modulus_unit_ne (a : Fˣ) : (((modulus (a : F) : ℝ≥0) : ℝ) : ℂ) ≠ 0 := by sorry
