-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.regularised_C2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:57:20.833132+00:00
-- url     : https://prove2.me/submissions/0b754d77-5762-42ae-8a09-b1d2fe8df803

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_25.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_NormIteratedFDerivCompLeOfIsOpen
import Definitions.hex_00.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPropertyF
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_27.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2
import Theorems.hex_01.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Giv_regularised_eq_regMax_near
import Theorems.hex_35.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Giv_arg_C2_on_compact
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_ff.hex_08.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_PropertyF_proof_b406e2a1545b
import Theorems.hex_95.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularizedMaxConvergenceC2_proof_f4030eb08b08
import Theorems.hex_e0.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TendstoC2On_congr_open_2dadd8314720
import Theorems.hex_38.hex_32.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_tendstoUniformlyOn_finset_biUnion_dcc418bb0dcf
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_43.hex_88.Thm_P2M_GroundTheory_Heights__Heights_ProjTopology_isOpen_iff_3d007405dc62
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_f5.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Regular_GlueRegularised_proof_be8bfe7e35e8
import Theorems.hex_ea.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_Regular_RegChartData_isOpen_Yo_98ca97526c8d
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open Metric Set
open scoped ContDiff
open ReciprocityTheory.AnForm.A (Mollifier molli shrink regMax coordDiv limsupExt)
open GroundTheory.Heights₂.Heights.AnalyticLimit
open GroundTheory.Heights₂.Heights.Regular (RegChartData PotentialCharts)
noncomputable section
variable {D : ℕ} {X : Type*} [TopologicalSpace X] {A : FinHolAtlas D X}
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (R : RegChartData A) (ρ : Mollifier D) {η : Fin R.N → X → ℝ} {Cη : ℝ}
    (hcut : R.IsCutoffFamily η Cη) {Kt e : ℝ → ℝ} (hK : Tendsto Kt (𝓝[>] 0) atTop)
    (he : Tendsto e (𝓝[>] 0) (𝓝 0)) (het : ∀ t, 0 < t → t ≤ e t)
    (hcmp : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j k, ∀ x ∈ R.mid j ∩ R.mid k,
      |R.phReg ρ (Kt t) t j x - R.phReg ρ (Kt t) t k x| ≤ e t)
    (a : Fin A.n) {C : Set (Fin D → ℂ)} (hC : IsCompact C)
    (hCs : C ⊆ (A.chart a).target ∩ (A.chart a).symm ⁻¹' R.Yo) :
    TendstoC2On (fun t y => R.regularised ρ (Kt t) t (e t) η ((A.chart a).symm y))
      (fun y => R.ph ((A.chart a).symm y)) C := by
  classical
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 0 < e t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact ⟨ht, ht.trans_le (het t ht)⟩
  have hloc : ∀ y₀ ∈ C, ∃ r > 0, TendstoC2On
      (fun t y => R.regularised ρ (Kt t) t (e t) η ((A.chart a).symm y))
      (fun y => R.ph ((A.chart a).symm y)) (closedBall y₀ r) := by
    intro y₀ hy₀
    obtain ⟨N, hNo, hx₀, hNmid, hglue⟩ := regularised_eq_regMax_near R hcut ((A.chart a).symm y₀)
    have hO : IsOpen ((A.chart a).target ∩ (A.chart a).symm ⁻¹' (R.Yo ∩ N)) :=
      (A.chart a).isOpen_inter_preimage_symm (R.isOpen_Yo.inter hNo)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO y₀ ⟨(hCs hy₀).1, (hCs hy₀).2, hx₀⟩
    have hLO : closedBall y₀ (r / 2) ⊆ (A.chart a).target ∩ (A.chart a).symm ⁻¹' (R.Yo ∩ N) :=
      (closedBall_subset_ball (by linarith)).trans hball
    refine ⟨r / 2, by positivity, ?_⟩
    have hdata := fun i : {j // (A.chart a).symm y₀ ∈ R.mid j} =>
      arg_C2_on_compact R ρ hcut hK he het i.1 a (isCompact_closedBall y₀ (r / 2))
        (fun y hy => ⟨(hLO hy).1, (hLO hy).2.1, hNmid i.1 i.2 (hLO hy).2.2⟩)
    choose Uj hUo hLU hfC hargC hT M hM using hdata
    obtain ⟨U, hU⟩ : ∃ U : Set (Fin D → ℂ),
        U = ((A.chart a).target ∩ (A.chart a).symm ⁻¹' N) ∩ ⋂ i, Uj i := ⟨_, rfl⟩
    have hUo' : IsOpen U := hU ▸
      ((A.chart a).isOpen_inter_preimage_symm hNo).inter (isOpen_iInter_of_finite hUo)
    have hLU' : closedBall y₀ (r / 2) ⊆ U := fun y hy => by
      rw [hU]
      exact ⟨⟨(hLO hy).1, (hLO hy).2.2⟩, mem_iInter.2 fun i => hLU i hy⟩
    have hUj : ∀ i, U ⊆ Uj i := fun i y hy => by
      rw [hU] at hy
      exact mem_iInter.1 hy.2 i
    have hUN : ∀ y ∈ U, (A.chart a).symm y ∈ N := fun y hy => by
      rw [hU] at hy
      exact hy.1.2
    obtain ⟨Mt, hMt⟩ : ∃ Mt : ℝ, Mt = ∑ i, |M i| := ⟨_, rfl⟩
    have hc : Nonempty {j // (A.chart a).symm y₀ ∈ R.mid j} := inferInstance
    have H := RegularizedMaxConvergenceC2.proof {j // (A.chart a).symm y₀ ∈ R.mid j} U (closedBall y₀ (r / 2))
      (fun y => R.ph ((A.chart a).symm y))
      (fun t i y => R.phReg ρ (Kt t) t i.1 ((A.chart a).symm y) +
        4 * e t * η i.1 ((A.chart a).symm y))
      e (fun t => Mt * (t + e t)) hUo' hLU' ((hfC hc.some).mono (hUj _)) ?ev he hT ?grad ?ratio
    · refine TendstoC2On.congr_open hUo' hLU' ?_ H
      filter_upwards [hpos, hcmp] with t ht hct y hy
      exact hglue ρ (Kt t) t (e t) ht.2.le hct _ (hUN y hy)
    case ev =>
      filter_upwards [hpos, eventually_all.2 fun i => hargC i] with t ht hcd
      exact ⟨ht.2, fun i => (hcd i).mono (hUj i)⟩
    case grad =>
      filter_upwards [hpos, eventually_all.2 fun i => hM i] with t ht hMj i y hy
      have hnn : 0 ≤ t + e t := by linarith [ht.1, ht.2]
      calc _ ≤ M i * (t + e t) := hMj i y hy
        _ ≤ |M i| * (t + e t) := mul_le_mul_of_nonneg_right (le_abs_self _) hnn
        _ ≤ Mt * (t + e t) := mul_le_mul_of_nonneg_right (by
            rw [hMt]
            exact Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _)
              (Finset.mem_univ i)) hnn
    case ratio =>
      have hK0 : Tendsto (fun t => 4 * Mt ^ 2 * e t) (𝓝[>] 0) (𝓝 0) := by
        simpa using he.const_mul (4 * Mt ^ 2)
      refine squeeze_zero' ?_ ?_ hK0
      · filter_upwards [hpos] with t ht
        exact div_nonneg (sq_nonneg _) ht.2.le
      · filter_upwards [hpos] with t ht
        obtain ⟨ht0, hε⟩ := ht
        rw [div_le_iff₀ hε]
        have h1 : t ≤ e t := het t ht0
        have h2 : 0 ≤ t + e t := by linarith
        have h3 : t + e t ≤ 2 * e t := by linarith
        calc (Mt * (t + e t)) ^ 2 = Mt ^ 2 * (t + e t) ^ 2 := by ring
          _ ≤ Mt ^ 2 * (2 * e t) ^ 2 := by gcongr
          _ = 4 * Mt ^ 2 * e t * e t := by ring
  choose! r hr hTr using hloc
  obtain ⟨T, hTC, hcov⟩ := hC.elim_nhds_subcover (fun y => closedBall y (r y))
    fun y hy => closedBall_mem_nhds y (hr y hy)
  exact ⟨(tendstoUniformlyOn_finset_biUnion T _ fun y hy => (hTr y (hTC y hy)).1).mono hcov,
    (tendstoUniformlyOn_finset_biUnion T _ fun y hy => (hTr y (hTC y hy)).2.1).mono hcov,
    (tendstoUniformlyOn_finset_biUnion T _ fun y hy => (hTr y (hTC y hy)).2.2).mono hcov⟩
end GlobalTheory.CompanionTheory.Ar.Giv
