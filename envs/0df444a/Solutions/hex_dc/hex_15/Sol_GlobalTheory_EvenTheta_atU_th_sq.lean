-- Prove2me | solution 1 for GlobalTheory.EvenTheta.atU_th_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:54:34.274736+00:00
-- url     : https://prove2.me/submissions/ccd6dbb7-6cb6-4aed-830e-b5d22f4dc4ce

import Mathlib
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_fd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesSupNormMulPadicComplex
import Definitions.hex_f9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicComplexIntegralBoundedSeriesLaws
import Definitions.hex_b8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffNormLeOneOfIsogenySeriesIdentitiesStatement
import Definitions.hex_97.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpMvNegLogMvMul
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
import Definitions.hex_00.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameterStatement
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_19.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTwoTorsionBasicProperties
import Definitions.hex_b3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsogenyFibresEvenThetaSigmaStarSquareQuotientStatement
import Definitions.hex_54.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTaylorTorsionTranslateEvenThetaStatement
import Definitions.hex_9c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTranslateSqEqSigmaStarStatement
import Definitions.hex_ca.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaDoubleTranslateMulStatement
import Definitions.hex_6c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneEvenNormUnitAtTwoStatement
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_34.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTorsionTranslateIntegralSeriesStatement
import Definitions.hex_66.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaPointsIntegralNormConjugateLawsStatement
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_4f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaFunctionsOverTwoUnitAndIntegral
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_EvenTheta_lamC_one
import Theorems.hex_a4.hex_a6.Thm_GlobalTheory_EvenTheta_atU_sq
import Theorems.hex_11.hex_69.Thm_GlobalTheory_EvenTheta_alg_th
import Theorems.hex_36.hex_2f.Thm_GlobalTheory_EvenTheta_atU_sqTh
import Theorems.hex_8e.hex_ec.Thm_Formalism_L2_Th1_E_ScaledTorsionTransport_transport
import Theorems.hex_75.hex_f7.Thm_Formalism_MainNotions_Ext_CutA_lamC_one
import Theorems.hex_70.hex_ff.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_lamC_one
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_00.hex_08.Thm_GlobalTheory_EvenTheta_evenThetaTwoTorsion_basic_properties
import Theorems.hex_c8.hex_67.Thm_GlobalTheory_SerTransport_transport
import Theorems.hex_45.hex_d4.Thm_GlobalTheory_ThetaParam_lamC_one
import Theorems.hex_a7.hex_be.Thm_GlobalTheory_ThetaTransl_lamC_one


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
open GlobalTheory GlobalTheory.EvenTheta
variable {g : GL3Theta.G1 2} {t₀ : ℂ} (hok : g.Ok) (hlat : IsLat g.abelian₂) (hdisc : TaylorLogMetric.discr g.abelian₂ = 1)
  (h2 : g2 g.abelian₂ ∈ Qbar) (h3 : g3 g.abelian₂ ∈ Qbar)
  (hwp : ∀ t, InRationalLattice g.abelian₂ t → t ∉ g.abelian₂ → wpF g.abelian₂ t ∈ Qbar)
  (halg : ∀ x, InRationalLattice g.abelian₂ x → AlgEnt (U1 g.abelian₂ x (sgStar g.abelian₂)))
  (hnm : t₀ ∉ g.abelian₂) (htwo : 2 * t₀ ∈ g.abelian₂)
include hok hlat h2 h3 hwp halg hnm htwo
namespace GlobalTheory.EvenTheta
theorem _root_.solution : PowerSeries.constantCoeff (g.atU (GL3Theta.th0 g.abelian₂ t₀)) = 1 ∧
    g.atU (GL3Theta.th0 g.abelian₂ t₀) ^ 2 = ePhi1 g.lam g.abelian₂ g.C g.wq ^ 2 * lineSer g.wq⁻¹ (xAt g t₀) := by
  obtain ⟨-, h0, -, hsq, -⟩ := GlobalTheory.EvenTheta.evenThetaTwoTorsion_basic_properties g.abelian₂ hlat t₀ hnm htwo
  have ha := alg_th hlat halg hnm htwo
  refine ⟨by rw [((GlobalTheory.SerTransport.transport 2 g).2.2.1 _ ha).2, h0, lamC_one], ?_⟩
  rw [← (atU_sq g ha).2, ← (atU_sqTh hok hlat h2 h3 hwp halg hnm ⟨2, two_pos, by exact_mod_cast htwo⟩).2]
  exact congrArg _ (funext hsq)
end GlobalTheory.EvenTheta
