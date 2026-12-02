-- Prove2me | solution 1 for LevelTowerAlt.adapted_charts_regularization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:29:21.651162+00:00
-- url     : https://prove2.me/submissions/1219c7a1-5856-40de-8689-8a1cb39f2486

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_eb.hex_48.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ProdEqZeroIffCoordDiv
import Definitions.hex_44.hex_79.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SymmetricChartsCutoffFamily
import Definitions.hex_9a.hex_fb.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AdaptedChartsRegularization
import Theorems.hex_68.hex_37.Thm_LevelTowerAlt_exists_piece
import Theorems.hex_20.hex_d6.Thm_LevelTowerAlt_exists_local_term
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_cb.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Adapted_exists_piece
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum
import Theorems.hex_57.hex_85.Thm_LevelTowerAlt_contDiffAt_smoothOn_proj
import Theorems.hex_40.hex_38.Thm_LevelTowerAlt_cutoff_of_bumps
import Theorems.hex_84.hex_cc.Thm_LevelTowerAlt_exists_bumps
import Theorems.hex_51.hex_c6.Thm_LevelTowerAlt_exists_smooth_glue
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
namespace LevelTowerAlt
section
open GroundTheory.Heights₂.Heights.Regular (PotentialCharts)
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M.PLAux (chartPush)
open scoped ContDiff
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W)
variable (M : XModel D) (P : PotentialCharts M.atlas) (S : Fin P.N → Finset (Fin D.n))
private theorem contDiffAt_push_lemma_8 {T : Finset (Fin D.n)} {g : (Fin D.n → ℂ) → (Σ k, J k) → ℂ}
    (hg : IsPiece D T g) (k : Fin P.N) {b : (Fin D.n → ℂ) → ℝ} (hbc : IsCompact (tsupport b))
    (hbm : tsupport b ⊆ P.chartMid k) (hsm : M.atlas.SmoothOn (P.mid k) (chartPush (P.chart k) b))
    {y₀ : Fin D.n → ℂ} (hy₀ : y₀ ∈ Metric.ball (0 : Fin D.n → ℂ) 2) :
    ContDiffAt ℝ ∞ (fun y => chartPush (P.chart k) b (M.proj (g y))) y₀ := by
  have hmemev : ∀ᶠ v in 𝓝 y₀, g v ∈ mcPts (mCoordIdeal D.y) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy₀) hg.2.1
  by_cases h : M.proj (g y₀) ∈ P.mid k
  · exact contDiffAt_smoothOn_proj D M (P.isOpen_mid k) hsm (hg.1 y₀ hy₀) hmemev h
  · have hpc : ContinuousAt (fun y => M.proj (g y)) y₀ :=
      ((M.cont _ (hg.2.1 y₀ hy₀)).tendsto).comp
        (tendsto_nhdsWithin_iff.2 ⟨(hg.1 y₀ hy₀).continuousAt, hmemev⟩)
    have hbt : tsupport b ⊆ (P.chart k).target := hbm.trans Set.inter_subset_left
    have hKc : IsCompact ((P.chart k).symm '' tsupport b) :=
      hbc.image_of_continuousOn ((P.chart k).continuousOn_symm.mono hbt)
    have hKm : (P.chart k).symm '' tsupport b ⊆ P.mid k := by
      rintro _ ⟨t, ht, rfl⟩
      have h1 := hbm ht
      simp only [GroundTheory.Heights₂.Heights.Regular.PotentialCharts.chartMid, Set.mem_inter_iff,
        Set.mem_preimage] at h1
      exact h1.2
    have hev : ∀ᶠ y in 𝓝 y₀, M.proj (g y) ∉ (P.chart k).symm '' tsupport b :=
      hpc.preimage_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds (fun hm => h (hKm hm)))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    show chartPush (P.chart k) b (M.proj (g y)) = 0
    unfold chartPush
    by_cases hys : M.proj (g y) ∈ (P.chart k).source
    · rw [Set.indicator_of_mem hys]
      by_contra hne
      exact hy ⟨P.chart k (M.proj (g y)), subset_tsupport _ hne, (P.chart k).left_inv hys⟩
    · exact Set.indicator_of_notMem hys _
end
end LevelTowerAlt
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt
open ReciprocityTheory.AnForm.M.PLAux (chartPush)
namespace LevelTowerAlt
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : Ψ → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (D : ComponentData II Ψ K J Ω W) (M : XModel D) (P : GroundTheory.Heights₂.Heights.Regular.PotentialCharts M.atlas) (S : Fin P.N → Finset (Fin D.n)), Adapted M P S → FromSnc M P → ∃ (r : M.Xc → ℝ) (f : Fin P.N → (Fin D.n → ℂ) → ℝ) (Bf : ℝ), (∀ z ∈ D.Xo, 1 ≤ r (M.proj z)) ∧ (∀ j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f j) (P.chart j).target ∧ ∀ y ∈ (P.chart j).target, |f j y| ≤ Bf) ∧ ∀ j, ∀ y ∈ (P.chart j).target \ ReciprocityTheory.AnForm.A.coordDiv (S j), r ((P.chart j).symm y) = Real.exp 1 + f j y + ∑ i ∈ S j, Real.log (‖y i‖ ^ 2)⁻¹ := by
  intro K _ J _ II Ψ _ Ω _ _ W _ _ D M P S hA hF
  choose b hb using fun j => exists_bumps P j
  obtain ⟨C, hC⟩ := cutoff_of_bumps P b (fun j => (hb j).1) (fun j => (hb j).2.1)
    (fun j x hx => (hb j).2.2.1 _ ⟨x, subset_closure hx, rfl⟩) (fun j => (hb j).2.2.2.1)
    (fun j => (hb j).2.2.2.2)
  have hsm : ∀ k, M.atlas.SmoothOn (P.mid k) (chartPush (P.chart k) (b k)) := by
    intro k
    unfold ReciprocityTheory.AnForm.M.FinHolAtlas.SmoothOn
    intro a
    exact ((hC.smooth k a).add (contDiffOn_const (c := (1 : ℝ)))).congr (fun y _ => by simp)
  obtain ⟨β, hβ⟩ : ∃ β : Fin P.N → M.Xc → ℝ, β = fun k => chartPush (P.chart k) (b k) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Fin P.N → M.Xc → ℝ,
      L = fun k x => ∑ i ∈ S k, Real.log (‖P.chart k x i‖ ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : M.Xc → ℝ,
      r = fun x => Real.exp 1 + (∑ k, β k x * L k x) / ∑ k, β k x := ⟨_, rfl⟩
  have hβ0 : ∀ k x, 0 ≤ β k x := by
    intro k x
    rw [hβ]
    exact Set.indicator_nonneg (fun y _ => ((hb k).2.1 _).1) x
  have hB1 : ∀ x, 1 ≤ ∑ k, β k x := by
    intro x
    obtain ⟨j, hj⟩ := P.cover x
    have hxs : x ∈ (P.chart j).source :=
      P.closure_mid j (subset_closure (P.closure_inner j (subset_closure hj)))
    have h1 : β j x = 1 := by
      rw [hβ]
      show (P.chart j).source.indicator (b j ∘ P.chart j) x = 1
      rw [Set.indicator_of_mem hxs]
      exact (hb j).2.2.1 _ ⟨x, subset_closure hj, rfl⟩
    calc (1 : ℝ) = β j x := h1.symm
      _ ≤ ∑ k, β k x := Finset.single_le_sum (fun k _ => hβ0 k x) (Finset.mem_univ j)
  have hβL : ∀ k x, 0 ≤ β k x * L k x := by
    intro k x
    by_cases hxs : x ∈ (P.chart k).source
    · refine mul_nonneg (hβ0 k x) ?_
      rw [hL]
      beta_reduce
      refine Finset.sum_nonneg (fun i _ => ?_)
      have hx1 : ‖P.chart k x‖ < 1 :=
        mem_ball_zero_iff.1 (P.target_subset k ((P.chart k).map_source hxs))
      have hi : ‖P.chart k x i‖ ≤ 1 := (norm_le_pi_norm _ i).trans hx1.le
      rw [Real.log_inv]
      exact neg_nonneg.2 (Real.log_nonpos (by positivity) (pow_le_one₀ (norm_nonneg _) hi))
    · have h0 : β k x = 0 := by
        rw [hβ]
        show (P.chart k).source.indicator (b k ∘ P.chart k) x = 0
        exact Set.indicator_of_notMem hxs _
      rw [h0, zero_mul]
  have key : ∀ j, ∃ F : (Fin D.n → ℂ) → ℝ, ∃ Cj : ℝ,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (P.chart j).target ∧
      (∀ y ∈ (P.chart j).target, |F y| ≤ Cj) ∧
      ∀ y ∈ (P.chart j).target \ ReciprocityTheory.AnForm.A.coordDiv (S j),
        r ((P.chart j).symm y) = Real.exp 1 + F y + ∑ i ∈ S j, Real.log (‖y i‖ ^ 2)⁻¹ := by
    intro j
    obtain ⟨g, hg, hgs⟩ := exists_piece D M P S hA hF j
    obtain ⟨E, hE⟩ : ∃ E : (Fin D.n → ℂ) → ℝ, E = fun y =>
        (∑ k, β k (M.proj (g y)) * L k (M.proj (g y))) / (∑ k, β k (M.proj (g y))) -
          ∑ i ∈ S j, Real.log (‖y i‖ ^ 2)⁻¹ := ⟨_, rfl⟩
    have hloc : ∀ y₀ ∈ Metric.ball (0 : Fin D.n → ℂ) 2, ∃ q : (Fin D.n → ℂ) → ℝ,
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q y₀ ∧
          ∀ᶠ y in 𝓝 y₀, y ∉ ReciprocityTheory.AnForm.A.coordDiv (S j) → E y = q y := by
      intro y₀ hy₀
      choose q hq hqev using fun k => exists_local_term D M P S hA hg k (hb k).2.2.2.1
        ((hb k).2.2.2.2.trans Set.inter_subset_left) hy₀
      have hc : ∀ k, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => β k (M.proj (g y))) y₀ := by
        intro k
        rw [hβ]
        exact contDiffAt_push_lemma_8 D M P hg k (hb k).2.2.2.1 (hb k).2.2.2.2 (hsm k) hy₀
      refine ⟨fun y => (∑ k, β k (M.proj (g y)) * q k y) / (∑ k, β k (M.proj (g y))), ?_, ?_⟩
      · exact (ContDiffAt.sum fun k _ => (hc k).mul (hq k)).div (ContDiffAt.sum fun k _ => hc k)
          (ne_of_gt (lt_of_lt_of_le zero_lt_one (hB1 _)))
      · filter_upwards [Filter.eventually_all.2 hqev] with y hy hyT
        have hcl : ∀ k, β k (M.proj (g y)) * L k (M.proj (g y)) =
            β k (M.proj (g y)) * (∑ i ∈ S j, Real.log (‖y i‖ ^ 2)⁻¹ + q k y) := fun k => by
          rw [hβ, hL]
          exact hy k hyT
        have hB := hB1 (M.proj (g y))
        have hB0 : (∑ k, β k (M.proj (g y))) ≠ 0 := by linarith
        rw [hE]
        beta_reduce
        rw [Finset.sum_congr rfl (fun k _ => hcl k)]
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        field_simp
        ring
    obtain ⟨F, hFs, hFE⟩ := exists_smooth_glue Metric.isOpen_ball (S j) E hloc
    obtain ⟨Cj, hCj⟩ := (isCompact_closedBall (0 : Fin D.n → ℂ) 1).exists_bound_of_continuousOn
      (hFs.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))
    refine ⟨F, Cj, hFs.mono (fun y hy => Metric.ball_subset_ball (by norm_num) (P.target_subset j hy)),
      fun y hy => ?_, fun y hy => ?_⟩
    · have h1 := hCj y (Metric.ball_subset_closedBall (P.target_subset j hy))
      rwa [Real.norm_eq_abs] at h1
    · have hy1 : y ∈ Metric.ball (0 : Fin D.n → ℂ) 1 := P.target_subset j hy.1
      have hy2 : y ∈ Metric.ball (0 : Fin D.n → ℂ) 2 := Metric.ball_subset_ball (by norm_num) hy1
      have h1 := hFE y hy2 hy.2
      rw [hE] at h1
      beta_reduce at h1
      rw [hgs y hy.1, hr]
      beta_reduce
      linarith
  choose F Cb hFs hFb hFr using key
  refine ⟨r, F, ∑ j, |Cb j|, ?_, ?_, ?_⟩
  · intro z _
    rw [hr]
    beta_reduce
    have h1 := Real.add_one_le_exp 1
    have h2 : 0 ≤ (∑ k, β k (M.proj z) * L k (M.proj z)) / ∑ k, β k (M.proj z) :=
      div_nonneg (Finset.sum_nonneg fun k _ => hβL k _) (le_trans zero_le_one (hB1 _))
    linarith
  · intro j
    refine ⟨hFs j, fun y hy => (hFb j y hy).trans ((le_abs_self _).trans ?_)⟩
    exact Finset.single_le_sum (f := fun j => |Cb j|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  · intro j y hy
    exact hFr j y hy
end LevelTowerAlt
