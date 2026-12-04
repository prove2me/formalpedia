-- Prove2me | Theorems.hex_31.hex_ae.Thm_GlobalTheory_TorsionHeight_lamC_eq
-- name    : GlobalTheory.TorsionHeight.lamC_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:48:57.709378+00:00
-- url     : https://prove2.me/theorems/31aed17e-d749-5e8a-bf96-af87d1cc5d80
-- title:
--   Torsion Height: lam C eq
-- statement:
--   The Torsion Height construction uses the lam C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionPointLocalHeightEqOne.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionPointLocalHeightEqOne.lean#L44-L46

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoundMeansPosLogAreaNormalisedTheta
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_7d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstMulLogEqNSer
import Definitions.hex_19.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTwoTorsionBasicProperties
import Definitions.hex_9a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTaylorTorsionTranslateEvenTheta
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormThetaTranslateValueAtZeroPadicPeriodic
import Definitions.hex_bb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelEquationTangentAtLatticeParameter
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaEqProdSigmaStarSquareQuotient
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_23.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaTwoMulAtZeroStatement
import Definitions.hex_77.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DuplicationFormulaMaxNormEqCpUnitDiscriminantStatement
import Definitions.hex_b3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeTranslateHalfPeriodSigmaStarPowEightMulEqStatement
import Definitions.hex_74.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointLocalHeightEqOne
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.TorsionHeight

theorem GlobalTheory.TorsionHeight.lamC_eq {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]} {ι : ℂ ≃+* ℂ_[p]}
    (hι : ∀ x : Qbar, ι (x : ℂ) = lam x) {x : ℂ} (hx : x ∈ Qbar) : lamC lam x = ι x := by sorry
