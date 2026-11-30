-- Prove2me | solution 1 for LevelTowerAlt.Bdd.chart_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:46:57.611804+00:00
-- url     : https://prove2.me/submissions/a48745c7-b016-4ad8-89d7-3c8813682c6a

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_81.hex_be.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LimsupAddTendsto
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
import Definitions.hex_f4.hex_00.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_PotentialChartsRegularBound
import Theorems.hex_87.hex_8e.Thm_LevelTowerAlt_Bdd_proj_mem_Yo
import Theorems.hex_55.hex_a2.Thm_LevelTowerAlt_Bdd_relative_weight_projection
import Theorems.hex_e5.hex_de.Thm_LevelTowerAlt_Bdd_analyticAt_sec
import Theorems.hex_41.hex_68.Thm_LevelTowerAlt_Bdd_exists_factor
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_96.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SncPiece_isOpen_offBd
import Theorems.hex_ce.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SncPiece_logHom_log
import Theorems.hex_8b.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SncPiece_mem_Xo_of_offBd
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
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
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum
import Theorems.hex_5c.hex_16.Thm_LevelTowerAlt_Bdd_PH_add
import Theorems.hex_dd.hex_4f.Thm_LevelTowerAlt_Bdd_PH_const_mul
import Theorems.hex_11.hex_a2.Thm_LevelTowerAlt_Bdd_PH_log_norm
import Theorems.hex_2c.hex_2f.Thm_LevelTowerAlt_Bdd_PH_sum
import Theorems.hex_d4.hex_a5.Thm_LevelTowerAlt_Bdd_local_psh
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_2f.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Regular_analyticAt_comp_symm_of_holoOn_7994d19dece0
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt LevelTowerAlt.Bdd
open Metric Set
open ReciprocityTheory.AnForm.A (IsPsh coordDiv)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open GroundTheory.Heights₂.Heights.Regular
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {D : ComponentData II Ψ K J Ω W} (M : XModel D)
variable {ref : HermLine J} {w : ((Σ k, J k) → ℂ) → ℝ} (P : PotentialCharts M.atlas)
namespace LevelTowerAlt.Bdd
theorem _root_.solution (hth : ThRef M ref P.th) (hL : LogHom D ref.a w) (hP : ChartPsh D w) (hC : ChartCont D w)
    (j : Fin P.N) {v : Fin D.n → ℂ} (hv : v ∈ (P.chart j).target) (hY : ∀ᶠ u in 𝓝 v, (P.chart j).symm u ∈ Yo M) :
    ContinuousAt (fun u => P.q j u + ph0 M ref w ((P.chart j).symm u)) v ∧
      ∃ V, IsOpen V ∧ v ∈ V ∧ IsPsh V fun u => P.q j u + ph0 M ref w ((P.chart j).symm u) := by
  classical
  obtain ⟨a, F, hF, hev⟩ := exists_factor M (P.compat j) hv
  have hxs := (P.chart j).map_target hv
  obtain ⟨U, hU, hxU, hUs, s, hs, hh, G, hG, hGe⟩ := hth _ _ (P.th.mem_U ((P.chart j).symm v))
  obtain ⟨W', hW, hxW, G', hG', hGe'⟩ := P.q_th j _ _ ⟨P.th.mem_U ((P.chart j).symm v), hxs⟩
  have a1 := analyticAt_comp_symm_of_holoOn (P.compat j) hG hxU hxs
  have a2 := analyticAt_comp_symm_of_holoOn (P.compat j) hG' hxW hxs
  rw [(P.chart j).right_inv hv] at a1 a2
  have hb := hev.self_of_nhds.1
  have hm := (D.chart a).mem _ hb
  choose i hi using hm.1
  have hγ : ∀ k, AnalyticAt ℂ (fun u => (D.chart a).γ (F u) ⟨k, i k⟩) v := fun k =>
    analyticAt_pi_iff.1 (((D.chart a).analytic _ hb).comp hF) ⟨k, i k⟩
  have hsa := fun k => analyticAt_sec M (P.compat j) hh hv hxU ⟨k, i k⟩
  have hs0 : ∀ k, s ((P.chart j).symm v) ⟨k, i k⟩ ≠ 0 := by
    obtain ⟨c, hc, e⟩ := (M.fibre _ hm _ (hs _ hxU).1).1 (hev.self_of_nhds.2.trans (hs _ hxU).2.symm)
    intro k
    rw [e]
    exact mul_ne_zero (hc k) (hi k)
  have hPH : PH (fun u => (∑ k, (ref.a k : ℝ) *
      Real.log ‖s ((P.chart j).symm u) ⟨k, i k⟩ / (D.chart a).γ (F u) ⟨k, i k⟩‖) +
        ((G ((P.chart j).symm u)).re + (G' ((P.chart j).symm u)).re)) v :=
    (PH.sum _ fun k _ => (PH.log_norm ((hsa k).div (hγ k) (hi k)) (div_ne_zero (hs0 k) (hi k))).const_mul _).add
      (PH.add ⟨_, a1, Eventually.of_forall fun _ => rfl⟩ ⟨_, a2, Eventually.of_forall fun _ => rfl⟩)
  have hbd : ∀ᶠ u in 𝓝 v, F u ∈ offBd D a := by
    filter_upwards [hev, hY] with u h1 h2
    exact ⟨h1.1, (proj_mem_Yo M ((D.chart a).mem _ h1.1)).1 (h1.2 ▸ h2)⟩
  refine local_psh (SncPiece.isOpen_offBd D a) (hC a) (hP a) hF hbd.self_of_nhds hPH ?_
  filter_upwards [hev, hbd, (P.chart j).open_target.mem_nhds hv,
    ((P.chart j).continuousAt_symm hv).eventually (hU.mem_nhds hxU),
    ((P.chart j).continuousAt_symm hv).eventually (hW.mem_nhds hxW),
    eventually_all.2 fun k => (hγ k).continuousAt.eventually_ne (hi k)] with u h1 h2 h3 h4 h5 h6
  have hXo := SncPiece.mem_Xo_of_offBd D h2
  obtain ⟨c, hc, e⟩ := (M.fibre _ hXo.1 _ (hs _ h4).1).1 (h1.2.trans (hs _ h4).2.symm)
  have e1 := hGe _ h4
  have e2 := hGe' _ ⟨⟨h5, hUs h4⟩, (P.chart j).map_target h3⟩
  rw [(P.chart j).right_inv h3] at e2
  have e3 := relative_weight_projection M hL hXo
  rw [h1.2] at e3
  have e4 := SncPiece.logHom_log D ref _ hXo c hc
  simp only at e4
  rw [← e] at e4
  have e5 : ∀ k, s ((P.chart j).symm u) ⟨k, i k⟩ / (D.chart a).γ (F u) ⟨k, i k⟩ = c k := fun k => by
    rw [e]
    exact mul_div_cancel_right₀ _ (h6 k)
  simp only [e5]
  linarith
end LevelTowerAlt.Bdd
