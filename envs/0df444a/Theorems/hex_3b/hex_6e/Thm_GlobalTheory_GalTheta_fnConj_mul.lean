-- Prove2me | Theorems.hex_3b.hex_6e.Thm_GlobalTheory_GalTheta_fnConj_mul
-- name    : GlobalTheory.GalTheta.fnConj_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:40:46.005282+00:00
-- url     : https://prove2.me/theorems/3b6e69a4-08e0-5dbe-a804-247525ce0bea
-- title:
--   Gal Theta: fn Conj mul
-- statement:
--   The Gal Theta construction uses the fn Conj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslateGaloisRationalityCmPoints.lean#L177-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslateGaloisRationalityCmPoints.lean#L177-L192

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_92.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTorsionTranslatesOddThetaProductStatement
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsComplexEndomorphismEqOnCountableStatement
import Definitions.hex_36.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImaginaryQuadraticFieldStructureStatement
import Definitions.hex_98.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorConjugateTangentSpacePadZeroColumnsStatement
import Definitions.hex_62.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignedTranslationAddSelfDualLatticeStatement
import Definitions.hex_c2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNonzeroThetaOfFiniteLevelAverageStatement
import Definitions.hex_9d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateLevelFourStatement
import Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNsmulPaddedLatticeMemBasisProductStatement
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdaptedTorsionLiftDeeperLevelStatement
import Definitions.hex_34.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdaptedPointChangeOfRationalBasisStatement
import Definitions.hex_d2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCombPeriodicTwiceLevelStatement
import Definitions.hex_6c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOddPrimePhaseConjInvariantStatement
import Definitions.hex_27.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateGaloisRationalityCmPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.GalTheta

theorem GlobalTheory.GalTheta.fnConj_mul (D : D7) {N N' : ℕ} (M : IntermediateField ℚ ℂ) (ρ : M →ₐ[ℚ] ℂ) (a : ℂ) (ha : a ∈ M)
    (F : VC D N N' → ℂ) (hF : Differentiable ℂ F) (hM : CoefIn D F M) :
    fnConj D M ρ (fun z => a * F z) = fun z => cj M ρ a * fnConj D M ρ F z := by sorry
