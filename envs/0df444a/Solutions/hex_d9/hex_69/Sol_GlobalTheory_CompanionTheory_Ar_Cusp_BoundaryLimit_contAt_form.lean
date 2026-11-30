-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.contAt_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:01:14.522509+00:00
-- url     : https://prove2.me/submissions/0575bb32-016a-409f-aa01-f9035594ee76

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_b1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsKerProjStatement
import Definitions.hex_1a.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartWSaturatedAndContinuousSectionStatement
import Definitions.hex_b9.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MemChartWOfContinuousPeriodStatement
import Definitions.hex_38.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsEigenComponentPolynomialStatement
import Definitions.hex_0f.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenComponentSpanRelIndexCriterionStatement
import Definitions.hex_2a.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsContinuousChangeOfFrameStatement
import Definitions.hex_f7.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetMulNormSqDetStatement
import Definitions.hex_d3.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetImEqZeroStatement
import Definitions.hex_33.hex_be.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFamilyInIdealOfIsOFamilyStatement
import Definitions.hex_e0.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NzEqNzOfAndPosStatement
import Definitions.hex_98.hex_89.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetPosOfSemidefiniteTransversalStatement
import Definitions.hex_2b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenComponentAppendIndependentSpanStatement
import Definitions.hex_07.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQHermitianAndRealPairingStatement
import Definitions.hex_c1.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQContinuousAtAndLocalSolutionStatement
import Definitions.hex_08.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodDecompositionNearBoundary
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
theorem _root_.solution {n g : ℕ} (u u' : (Fin n → ℂ) → Fin g → ℂ) (Q : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ)
    (hu : ContinuousAt u 0) (hu' : ContinuousAt u' 0) (hQ : ContinuousAt Q 0) :
    ContinuousAt (fun z => u z ⬝ᵥ Q z *ᵥ star (u' z)) 0 := by
  have hc : Continuous (fun t : (Fin g → ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      t.1 ⬝ᵥ t.2.1 *ᵥ star t.2.2) :=
    continuous_fst.dotProduct ((continuous_fst.comp continuous_snd).matrix_mulVec
      (continuous_star.comp (continuous_snd.comp continuous_snd)))
  exact ContinuousAt.comp (f := fun z => (u z, Q z, u' z)) hc.continuousAt (hu.prodMk (hQ.prodMk hu'))
end GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
