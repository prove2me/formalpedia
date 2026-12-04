-- Prove2me | Theorems.hex_40.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_cxChartModel
-- name    : GlobalTheory.CompanionTheory.Ar.Pub.CxChart.cxChartModel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:16:09.754499+00:00
-- url     : https://prove2.me/theorems/40686527-bb4d-5fba-bf88-615b82458484
-- title:
--   Cx Chart: cx Chart Model
-- statement:
--   The Cx Chart construction uses the cx Chart Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsWeightedHomogeneousOfIsMultiHomog.lean#L163-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsWeightedHomogeneousOfIsMultiHomog.lean#L163-L180

import Mathlib
import Definitions.hex_17.hex_d9.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelong_e61d89ea90cf58ae
import Definitions.hex_cd.hex_cd.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__SheetDensityEqSetSheetDensity_cb85824e9bfdd8ba
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_e7.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheetB
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_34.hex_e9.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChart
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_d5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxPosDens
import Definitions.hex_a5.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxSimple
import Definitions.hex_1a.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartZeroSet
import Definitions.hex_e9.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartDim
import Definitions.hex_aa.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PGoodChartZeroSet
import Definitions.hex_4b.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PGoodChartDim
import Definitions.hex_48.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PGoodChartModel
import Definitions.hex_a9.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PConeVanishingHomog
import Definitions.hex_4b.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PConeSliceIdeal
import Definitions.hex_68.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartDehomogPrime
import Definitions.hex_38.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PComponentsGenericCount
import Definitions.hex_f8.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSheetLift
import Definitions.hex_44.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsGenericCount
import Definitions.hex_00.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsSheetSimpleNull
import Definitions.hex_a5.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SetSegreConeSmul
import Definitions.hex_2a.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsWeightedHomogeneousOfIsMultiHomog
import Theorems.hex_35.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_comp_mul_homog
import Theorems.hex_cd.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_Geo_diag_of_homog
import Theorems.hex_2a.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eval_psiPoly
import Theorems.hex_cb.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eval_segMono
import Theorems.hex_00.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_psiPoly_homog
import Theorems.hex_9d.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_Geo_segMono_homog
import Theorems.hex_c4.hex_b3.Thm_ReciprocityTheory_ChartRestriction_G_Geo_weight_blkW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.CxChart
open MvPolynomial GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ComplexSets
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver segre scaleBlock)
open ReciprocityTheory.AnForm.R (conePts)
open GoodChartModel Matrix
open ReciprocityTheory.ChartRestriction.G.Geo (blkW weight_blkW segMono eval_segMono segMono_homog psiPoly eval_psiPoly psiPoly_homog
  comp_mul_homog diag_of_homog)
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Pub.CxChart.cxChartModel {Q : Ideal (MRingOver ℂ ι)} {e : ℕ} (hQ : CxInt.IsCxVar Q e) {m : ℕ}
    (σ : Fin m ≃ ((k : K) → ι k)) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (hΨ : CxInt.IsSetGoodProj (conePts Q) Ψ) :
    zeroSet (setChartIdeal (conePts Q) σ Ψ) = setChartSet (conePts Q) σ Ψ ∧
      ∀ J ∈ (setChartIdeal (conePts Q) σ Ψ).minimalPrimes,
        ringKrullDim (MvPolynomial (Fin m) ℂ ⧸ J) = (e : ℕ) ∧ IsFiniteProjection J (chartProjMatrix σ Ψ) := by sorry
