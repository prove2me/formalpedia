-- Prove2me | Theorems.hex_00.hex_ce.Thm_GlobalTheory_CompanionTheory_FexMain_L_unfold
-- name    : GlobalTheory.CompanionTheory.FexMain.L_unfold
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:59:37.206427+00:00
-- url     : https://prove2.me/theorems/00ce559d-c5ad-55cf-950f-788f84d4a73e
-- title:
--   Fex Main: L unfold
-- statement:
--   The Fex Main construction uses the L unfold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaRankTwoFunctionalEquation.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaRankTwoFunctionalEquation.lean#L57-L61

import Mathlib
import Definitions.hex_2b.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_FourierExpansionCentral
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_03.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralScalarEqWhittakerScalar
import Definitions.hex_40.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasseNormGroupProperty
import Definitions.hex_79.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSupportProperty
import Definitions.hex_91.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedDatumValueAtZero
import Definitions.hex_01.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetFinAtMemIntegralGL
import Definitions.hex_d1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicRealPartPropertiesStatement
import Definitions.hex_51.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalWhittakerCentralCharacterStatement
import Definitions.hex_ab.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormGlobalCentralScalarEqOneStatement
import Definitions.hex_14.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRepresentativesForAdmissibleDataStatement
import Definitions.hex_51.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteNormOneUnitsTrivialValuationStatement
import Definitions.hex_2b.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSumOverCosetRepresentativesStatement
import Definitions.hex_fb.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionDiagonalStatement
import Definitions.hex_01.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionUnitRotationStatement
import Definitions.hex_ad.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaGlobalCharacterStatement
import Definitions.hex_8b.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaModulusRationalStatement
import Definitions.hex_4a.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormEqualsComplexAbsSqStatement
import Definitions.hex_69.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIntegralUnitShiftStatement
import Definitions.hex_84.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitTranslateValuationStatement
import Definitions.hex_84.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaZeroTermUnipotentInvariantStatement
import Definitions.hex_f5.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaFourierCoefficientHasSumStatement
import Definitions.hex_f5.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalUnitIntegralAlmostEverywhereStatement
import Definitions.hex_e1.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationVectorHomomorphismStatement
import Definitions.hex_c4.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableLocalThetaCoefficientStatement
import Definitions.hex_5a.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedLocalThetaCoefficientStatement
import Definitions.hex_88.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalThetaCoefficientUnitInvariantStatement
import Definitions.hex_ef.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardLocalCoefficientValuesStatement
import Definitions.hex_9d.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCoefficientVanishesAtLargeOrderStatement
import Definitions.hex_9e.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCoefficientNormOneTwistStatement
import Definitions.hex_5c.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldCoefficientNormOneTwistStatement
import Definitions.hex_db.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWhittakerDiagonalNormStatement
import Definitions.hex_43.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWhittakerDiagonalNormStatement
import Definitions.hex_16.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaZeroTermNormInvarianceStatement
import Definitions.hex_77.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductCharacterNormOneTrivialStatement
import Definitions.hex_af.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharactersTrivialOfNonzeroAverageStatement
import Definitions.hex_fa.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaRankTwoFunctionalEquation
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexMain

theorem GlobalTheory.CompanionTheory.FexMain.L_unfold : ∀ {H A : Type} [CommGroup H] [AddCommGroup A] (T : AddSubgroup A) (φ : H → A), (∀ h, φ h ∈ T) →
  (∀ a b, φ (a * b) = φ a + φ b) → ∀ R : Finset A, (∀ r ∈ R, r ∈ T) →
  (∀ m ∈ T, ∃! r, r ∈ R ∧ ∃ h, m = r + φ h) → Finite {h : H // φ h = 0} →
  ∀ (F : A → ℂ) (s : ℂ), HasSum (fun m : T => F m) s →
    HasSum (fun h : H => ∑ r ∈ R, F (r + φ h)) ((Nat.card {h : H // φ h = 0} : ℂ) * s) := by sorry
