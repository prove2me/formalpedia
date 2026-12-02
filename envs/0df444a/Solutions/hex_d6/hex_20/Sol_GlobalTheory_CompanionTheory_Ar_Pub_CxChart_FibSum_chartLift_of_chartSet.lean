-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Pub.CxChart.FibSum.chartLift_of_chartSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:23:48.023161+00:00
-- url     : https://prove2.me/submissions/c0508568-7428-48f3-ba16-08f0374fa7c2

import Mathlib
import Definitions.hex_17.hex_d9.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelong_e61d89ea90cf58ae
import Definitions.hex_cd.hex_cd.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__SheetDensityEqSetSheetDensity_cb85824e9bfdd8ba
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_d5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxPosDens
import Definitions.hex_a5.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxSimple
import Definitions.hex_6e.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreChartProjObjects
import Definitions.hex_95.hex_99.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MemChartComponents
import Definitions.hex_71.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsSegreChartFibreSum
import Definitions.hex_37.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartDensityIntegrable
import Theorems.hex_35.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_FibSum_bsmul_mem_conePts
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_da.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_exists_minimalPrime_of_mem_zeroSet_bec41c23127d
import Theorems.hex_f2.hex_52.Thm_P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_exists_poly_of_not_mem_430eeba38b88
import Theorems.hex_b9.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_isClosed_zeroSet_810ad2b926e3
import Theorems.hex_b1.hex_81.Thm_P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_isSectionOn_ofWeight_one_92d497fd4c70
import Theorems.hex_c4.hex_21.Thm_P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_logNorm_ofWeight_one_dd061637f25d
import Theorems.hex_eb.hex_90.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_isClosed_zeroSet_b1e5ce62660e
import Theorems.hex_40.hex_57.Thm_P2M_GroundTheory_Heights__Heights_TubeFormComparison_isClosed_zeroSet_fca0401c6138
import Theorems.hex_5a.hex_41.Thm_P2M_GroundTheory_Heights__Heights_chartLift_segre_apply_6eeb1c8817f9
import Theorems.hex_f3.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_chartProjMatrix_mulVec_44e4e5c17922
import Theorems.hex_e4.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_chartWeight_of_coord_6d29224d3334
import Theorems.hex_19.hex_83.Thm_P2M_GroundTheory_Heights__Heights_segre_chartLift_cde5bc6f2110
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Pub.CxInt GlobalTheory.CompanionTheory.Ar.Pub.CxComp Filter Topology
open ReciprocityTheory.AnForm.R (conePts)
open GlobalTheory.CompanionTheory.Ar.Pub.CxChart (chartSet chartComponents chartSection domCell absLogNorm)
open GroundTheory.Heights₂.Heights (chartProjMatrix chartWeight chartPot chartDens chartAbsDens)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.CxChart GlobalTheory.CompanionTheory.Ar.Pub.CxChart.FibSum
open scoped Matrix
open GroundTheory.Heights₂.Heights (chartLift chartProjMatrix_mulVec chartWeight_of_coord segre_chartLift
  chartLift_segre_apply IsSheetAt sheetSum)
open GroundTheory.Heights₂.Heights.ComplexSets (zeroSet IsFiniteProjection)
open GroundTheory.Heights₂.Heights.PtsSegreChartFibreSum (isClosed_zeroSet exists_minimalPrime_of_mem_zeroSet
  exists_poly_of_not_mem logNorm_ofWeight_one isSectionOn_ofWeight_one)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable [DecidableEq K]
namespace GlobalTheory.CompanionTheory.Ar.Pub.CxChart.FibSum
theorem _root_.solution {m : ℕ} {Q : Ideal (MRingOver ℂ ι)} (hQ : IsMultiHomogIdeal Q)
    {σ : Fin m ≃ ((k : K) → ι k)} {i : (k : K) → ι k} {x : Fin m → ℂ}
    (hx : x ∈ chartSet (conePts Q) σ i) :
    chartLift σ i x ∈ conePts Q ∧ segre (chartLift σ i x) = fun i' => x (σ.symm i') := by
  obtain ⟨z, hz, hzi, rfl⟩ := hx
  have hne : ∀ k, z ⟨k, i k⟩ ≠ 0 := by
    have h1 : ∏ k, z ⟨k, i k⟩ ≠ 0 := by
      change segre z i ≠ 0
      rw [hzi]
      exact one_ne_zero
    exact fun k => (Finset.prod_ne_zero_iff.mp h1) k (Finset.mem_univ k)
  refine ⟨?_, ?_⟩
  · have heq : chartLift σ i (fun a => segre z (σ a)) = bsmul (fun k => (z ⟨k, i k⟩)⁻¹) z := by
      funext p
      obtain ⟨k, j⟩ := p
      rw [chartLift_segre_apply σ i z hzi k j]
      simp only [bsmul]
      ring
    rw [heq]
    exact bsmul_mem_conePts hQ (fun k => inv_ne_zero (hne k)) hz
  · rw [segre_chartLift σ i z hzi]
    funext i'
    simp
end GlobalTheory.CompanionTheory.Ar.Pub.CxChart.FibSum
