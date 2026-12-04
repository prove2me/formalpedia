-- Prove2me | solution 1 for GlobalTheory.PullBackSplit.int_of_mul_reflect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T17:33:35.559516+00:00
-- url     : https://prove2.me/submissions/0a3a7848-9f6e-4f90-9873-f5dc12684d7e

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoundMeansPosLogAreaNormalisedTheta
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
import Definitions.hex_f9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicComplexIntegralBoundedSeriesLaws
import Definitions.hex_fd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesSupNormMulPadicComplex
import Definitions.hex_7d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstMulLogEqNSer
import Definitions.hex_d3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCompEqCocycleMul
import Definitions.hex_19.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTwoTorsionBasicProperties
import Definitions.hex_9a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTaylorTorsionTranslateEvenTheta
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_4f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaFunctionsOverTwoUnitAndIntegral
import Definitions.hex_a1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameter
import Definitions.hex_ce.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneEvenNormUnitAtTwo
import Definitions.hex_d0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulByIntegralIsClosed
import Definitions.hex_25.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FstMemClosureNatCast
import Definitions.hex_69.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointPadicAbscissaNormLeOne
import Definitions.hex_f0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOrderParameterSeriesBoundedStatement
import Definitions.hex_37.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateProductSigmaStarPowLatticeLawStatement
import Definitions.hex_91.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointLocalHeightEqOneStatement
import Definitions.hex_9c.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormPadicWeierstrassModelAbscissaTwoTorsionLeOne
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_99.hex_ee.Thm_GlobalTheory_EvenTheta_SerRing_series_ring_laws
import Theorems.hex_5f.hex_98.Thm_GlobalTheory_EvenTheta_sup_norm_mul_padicComplex
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.PullBackSplit
open GlobalTheory.EvenTheta
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.PullBackSplit
theorem _root_.solution {f m : PowerSeries ℂ_[p]} (hf : BddSer f) (hm : IntSer m)
    (hm0 : PowerSeries.constantCoeff m = 0)
    (hmm : (PowerSeries.subst m (PowerSeries.subst m f : PowerSeries ℂ_[p]) : PowerSeries ℂ_[p]) = f)
    (h : IntSer (f * PowerSeries.subst m f)) : IntSer f := by
  have hS := (GlobalTheory.EvenTheta.SerRing.series_ring_laws p).2.2.2.2.2.1
  obtain ⟨B, hB⟩ := hf
  intro n
  by_contra hn
  push Not at hn
  have h1 := GlobalTheory.EvenTheta.sup_norm_mul_padicComplex p f _ 1 ⟨B, hB⟩ ⟨B, hS f m B hB hm hm0⟩ h n
  have h2 := hS (PowerSeries.subst m f) m 1 (fun j => by
    nlinarith [h1 j, norm_nonneg (PowerSeries.coeff j (PowerSeries.subst m f : PowerSeries ℂ_[p]))]) hm hm0 n
  rw [hmm] at h2
  linarith
end GlobalTheory.PullBackSplit
