-- Prove2me | solution 2 for GlobalTheory.FreeWeightInFF.inFF_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:07:40.568549+00:00
-- url     : https://prove2.me/submissions/60bb3b2c-c9f2-4a83-b875-62b819ca9763

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_05.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurablePhi
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeOfDet
import Definitions.hex_32.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuUnconditional
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_7c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SquareIntegrableSingularMetricOrderOne
import Theorems.hex_59.hex_e0.Thm_GlobalTheory_FreeWeightInFF_phiW_of_mem
import Theorems.hex_28.hex_95.Thm_GlobalTheory_FreeWeightInFF_measurable_phiW
import Theorems.hex_88.hex_6d.Thm_GlobalTheory_FreeWeightInFF_phiW_inv
import Theorems.hex_43.hex_a1.Thm_GlobalTheory_FreeWeightInFF_phiW_eq
import Theorems.hex_7f.hex_e3.Thm_GlobalTheory_FreeWeightInFF_localW_int
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9a.hex_63.Thm_GlobalTheory_ChartChange_chart_change
import Theorems.hex_07.hex_eb.Thm_GlobalTheory_DriftCovolume_finMu_unconditional
import Theorems.hex_bb.hex_45.Thm_GlobalTheory_FrameMeasureClosed_measInv_holds
import Theorems.hex_f8.hex_29.Thm_GlobalTheory_NormFactor_nfacLact_holds
import Theorems.hex_15.hex_2c.Thm_GlobalTheory_NormFactor_nfacRmul_holds
import Theorems.hex_8c.hex_0f.Thm_GlobalTheory_ProperDiscontinuity_lact_one
import Theorems.hex_40.hex_b1.Thm_GlobalTheory_SatOpen_isOpen_saturation
import Theorems.hex_33.hex_e7.Thm_GlobalTheory_Unfold_lintegral_fundSet_inter_le
import Theorems.hex_a8.hex_61.Thm_GlobalTheory_Up_DivInFFPf_ae_exists_ne
import Theorems.hex_b1.hex_88.Thm_GlobalTheory_Up_DivInFFPf_muF_lt_top
import Theorems.hex_c4.hex_9d.Thm_GlobalTheory_Up_DivInFFPf_real_bound
import Theorems.hex_91.hex_5b.Thm_GlobalTheory_Up_DivInFFPf_sum_pnorm_pos
import Theorems.hex_e7.hex_3c.Thm_GlobalTheory_Up_pnorm_sq_eq_exp
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_83.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_bmul_mem
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_34.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_lact_lact
import Theorems.hex_0a.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_lact_one
import Theorems.hex_51.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_lact_rmul
import Theorems.hex_b4.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_rmul_rmul
import Theorems.hex_43.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_lact
import Theorems.hex_9a.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_one
import Theorems.hex_ea.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_cpt_cont
import Theorems.hex_5b.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_lact
import Theorems.hex_b2.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_one
import Theorems.hex_47.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_cpt_zero
import Theorems.hex_2f.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_VanishPf_cpt_zero
import Theorems.hex_10.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_measInv_holds
import Theorems.hex_20.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ortho_holds
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
import Theorems.hex_de.hex_e6.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_real_bound
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FreeWeightInFF
open Filter GlobalTheory.Up GlobalTheory.Up.DivInFFPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (Xa : ArchInM X) (Fl : FlatM X Xa) (G : Wt X.Ψ r)
namespace GlobalTheory.FreeWeightInFF
theorem _root_.solution {T : ℕ} (hT1 : 1 ≤ T) (hnT : nd X ≤ T) {x0 : Frame X.Ψ r} (ho : IsOrth X x0)
    {FF : Set (V (nd X))} (hF : IsFundSet X x0 FF) {f g : Frame X.Ψ r → ℂ}
    (hf : X.IsSec (G + T • Xa.L) f) (hg : X.IsSec (G + T • Xa.L) g)
    (hfi : ∫⁻ z in FF, ENNReal.ofReal (X.pnorm (G + T • Xa.L) f (cpt X x0 z) ^ 2 *
      (∑ k, X.pnorm Xa.L (Xa.w k) (cpt X x0 z) ^ 2) ^ (-(T : ℝ))) ∂muF X x0 < ⊤)
    {C : ℝ} (hC : ∀ x ∈ X.dom,
      X.pnorm (G + T • Xa.L) g x ^ 2 ≤ C * (∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2) ^ T)
    (hvan : VanS X Fl.xs Fl.s (T - nd X) (fun x => f x - g x)) :
    InFF X x0 (Wfree Xa Fl G T) FF (fun x => f x - g x) := by
  have hM := GlobalTheory.FrameMeasureClosed.measInv_holds (E := E)
  have hN := GlobalTheory.NormFactor.nfacRmul_holds (E := E)
  have hN' := GlobalTheory.NormFactor.nfacLact_holds (E := E)
  have hfin := GlobalTheory.DriftCovolume.finMu_unconditional r X
  have hd : X.IsSec (G + T • Xa.L) (fun x => f x - g x) := by
    refine ⟨hf.1.sub hg.1, fun x hx b hb => ?_, fun γ hγ x hx => ?_⟩
    · simp only [hf.2.1 x hx b hb, hg.2.1 x hx b hb]; ring
    · simp only [hf.2.2 γ hγ x hx, hg.2.2 γ hγ x hx]; ring
  have hφm := measurable_phiW Xa Fl G T hd
  have hφi := phiW_inv Xa Fl G hN hN' T hd
  have hφB : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r,
      phiW Xa Fl G T (fun x => f x - g x) (rmul x b) = phiW Xa Fl G T (fun x => f x - g x) x := by
    intro x hx b hb
    have := hφi 1 X.Γ.one_mem x hx b hb
    rwa [ReciprocityTheory.ChartRestriction.G.AR.Up.PairUnfoldPf.lact_one] at this

  have hloc : ∀ j, ∃ x1 : Frame X.Ψ r, ∃ ρ1 : ℝ, IsOrth X x1 ∧ 0 < ρ1 ∧
      Metric.ball (0 : V (nd X)) ρ1 ⊆ OmF X x1 ∧ (∃ b ∈ Bor X.Ψ r, Fl.xs j = rmul x1 b) ∧
      ∫⁻ y in Metric.ball (0 : V (nd X)) ρ1, phiW Xa Fl G T (fun x => f x - g x) (cpt X x1 y) ∂muF X x1 < ⊤ := by
    intro j
    obtain ⟨ρ, hρ, hint⟩ := hvan j
    have hexp : (-(((T - nd X : ℕ) : ℝ) + (nd X : ℝ) - 1 / 2)) = -((T : ℝ) - 1 / 2) := by
      rw [Nat.cast_sub hnT]; ring
    rw [hexp] at hint
    obtain ⟨ρ', hρ', hint'⟩ := localW_int Xa Fl G hT1 (fun x => f x - g x) (Fl.xs_mem j) hρ hint
    obtain ⟨x1, ho1, b, hb, hxs⟩ := ReciprocityTheory.ChartRestriction.G.AR.Up.ortho_holds r X (Fl.xs j) (Fl.xs_mem j)
    rw [hxs] at hint'
    obtain ⟨ρ1, hρ1, hsub, hfin1⟩ :=
      GlobalTheory.ChartChange.chart_change r X x1 b ho1 hb _ hφm hφB ρ' hρ' hint'
    exact ⟨x1, ρ1, ho1, hρ1, hsub, ⟨b, hb, hxs⟩, hfin1⟩
  choose x1 ρ1 ho1 hρ1 hsub hxb hfin1 using hloc
  obtain ⟨U, hU⟩ : ∃ U : Set (Frame X.Ψ r), U = ⋃ j, {x | ∃ y ∈ Metric.ball (0 : V (nd X)) (ρ1 j),
      ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, x = lact γ (rmul (cpt X (x1 j) y) b)} := ⟨_, rfl⟩
  have hUo : IsOpen U := by
    rw [hU]
    exact isOpen_iUnion fun j =>
      GlobalTheory.SatOpen.isOpen_saturation r X (x1 j) (ho1 j) _ Metric.isOpen_ball (hsub j)
  have hxsU : ∀ j, Fl.xs j ∈ U := by
    intro j
    obtain ⟨b, hb, hxs⟩ := hxb j
    rw [hU, Set.mem_iUnion]
    refine ⟨j, 0, Metric.mem_ball_self (hρ1 j), 1, X.Γ.one_mem, b, hb, ?_⟩
    rw [ReciprocityTheory.ChartRestriction.G.AR.Up.PairUnfoldPf.lact_one, ReciprocityTheory.ChartRestriction.G.AR.Up.IW.cpt_zero]
    exact hxs
  have hsat : ∀ x ∈ U, ∀ γ ∈ X.Γ, ∀ b ∈ Bor X.Ψ r, lact γ (rmul x b) ∈ U := by
    intro x hx γ hγ b hb
    rw [hU, Set.mem_iUnion] at hx ⊢
    obtain ⟨j, y, hy, γ0, hγ0, b0, hb0, rfl⟩ := hx
    refine ⟨j, y, hy, γ * γ0, X.Γ.mul_mem hγ hγ0, ReciprocityTheory.ChartRestriction.G.AR.Up.IW.bmul X b0 b,
      ReciprocityTheory.ChartRestriction.G.AR.Up.IW.bmul_mem (X := X) hb0 hb, ?_⟩
    rw [← ReciprocityTheory.ChartRestriction.G.AR.Up.IW.lact_rmul, ReciprocityTheory.ChartRestriction.G.AR.Up.IW.lact_lact,
      ReciprocityTheory.ChartRestriction.G.AR.Up.IW.rmul_rmul]
  obtain ⟨K, hK⟩ := Fl.family_le_coords U hUo hxsU hsat
  have hAo : IsOpen (cpt X x0 ⁻¹' U) := hUo.preimage (ReciprocityTheory.ChartRestriction.G.AR.Up.PairUnfoldPf.cpt_cont X x0)

  have hae : (fun z => ENNReal.ofReal (‖f (cpt X x0 z) - g (cpt X x0 z)‖ ^ 2) * Wfree Xa Fl G T (cpt X x0 z))
      =ᵐ[(muF X x0).restrict FF] fun z => phiW Xa Fl G T (fun x => f x - g x) (cpt X x0 z) := by
    filter_upwards [ae_restrict_of_ae (GlobalTheory.Up.DivInFFPf.ae_exists_ne Xa Fl ho), ae_restrict_mem hF.1]
      with z hz hzF
    exact (phiW_eq Xa Fl G T (fun x => f x - g x) (x := cpt X x0 z) (hF.2.1 hzF) (hz (hF.2.1 hzF))).symm

  have h1 : ∫⁻ z in FF ∩ cpt X x0 ⁻¹' U, phiW Xa Fl G T (fun x => f x - g x) (cpt X x0 z) ∂muF X x0 < ⊤ := by
    have hsubU : FF ∩ cpt X x0 ⁻¹' U ⊆ ⋃ j, FF ∩ {z | ∃ y ∈ Metric.ball (0 : V (nd X)) (ρ1 j),
        ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, cpt X x0 z = lact γ (rmul (cpt X (x1 j) y) b)} := by
      intro z hz
      have hzU := hz.2
      rw [Set.mem_preimage, hU, Set.mem_iUnion] at hzU
      obtain ⟨j, hj⟩ := hzU
      exact Set.mem_iUnion.2 ⟨j, hz.1, hj⟩
    calc _ ≤ _ := lintegral_mono_set hsubU
      _ ≤ ∑' j, ∫⁻ z in FF ∩ {z | ∃ y ∈ Metric.ball (0 : V (nd X)) (ρ1 j),
          ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, cpt X x0 z = lact γ (rmul (cpt X (x1 j) y) b)},
            phiW Xa Fl G T (fun x => f x - g x) (cpt X x0 z) ∂muF X x0 := lintegral_iUnion_le _ _
      _ ≤ ∑' j, ∫⁻ y in Metric.ball (0 : V (nd X)) (ρ1 j),
            phiW Xa Fl G T (fun x => f x - g x) (cpt X (x1 j) y) ∂muF X (x1 j) :=
        ENNReal.tsum_le_tsum fun j => GlobalTheory.Unfold.lintegral_fundSet_inter_le hM r X x0 (x1 j) ho (ho1 j)
          FF hF _ hφm hφi _ Metric.isOpen_ball.measurableSet (hsub j)
      _ < ⊤ := by
        rw [tsum_fintype]
        exact ENNReal.sum_lt_top.2 fun j _ => hfin1 j

  have hc0 : (0 : ℝ) ≤ 2 * |K| ^ ((T : ℝ) - 1 / 2) := by positivity
  have hpt : ∀ z ∈ FF \ cpt X x0 ⁻¹' U, phiW Xa Fl G T (fun x => f x - g x) (cpt X x0 z) ≤
      ENNReal.ofReal (2 * |K| ^ ((T : ℝ) - 1 / 2)) *
        ENNReal.ofReal (X.pnorm (G + T • Xa.L) f (cpt X x0 z) ^ 2 *
          (∑ k, X.pnorm Xa.L (Xa.w k) (cpt X x0 z) ^ 2) ^ (-(T : ℝ))) +
      ENNReal.ofReal (2 * |K| ^ ((T : ℝ) - 1 / 2) * C) := by
    intro z hz
    have hx : cpt X x0 z ∈ X.dom := hF.2.1 hz.1
    have hxU : cpt X x0 z ∉ U := hz.2
    have hw0 := GlobalTheory.Up.DivInFFPf.sum_pnorm_pos (la := Xa.L) hx (Xa.w_nz _ hx)
    have hs0 : 0 ≤ ∑ k, X.pnorm Xa.L (Fl.s k) (cpt X x0 z) ^ 2 := by positivity
    have key := GlobalTheory.Up.DivInFFPf.real_bound (a := f (cpt X x0 z)) (b := g (cpt X x0 z)) hT1
      (Real.exp_pos (-phla X (G + T • Xa.L) (cpt X x0 z))).le
      (GlobalTheory.Up.pnorm_sq_eq_exp hx _ f) (GlobalTheory.Up.pnorm_sq_eq_exp hx _ g) hw0 hs0 (hK _ hx hxU) (hC _ hx)
    rw [phiW_of_mem Xa Fl G T _ hx, GlobalTheory.Up.pnorm_sq_eq_exp hx (G + T • Xa.L) (fun x => f x - g x),
      ← ENNReal.ofReal_mul hc0]
    exact (ENNReal.ofReal_le_ofReal key).trans ENNReal.ofReal_add_le
  have h2 : ∫⁻ z in FF \ cpt X x0 ⁻¹' U, phiW Xa Fl G T (fun x => f x - g x) (cpt X x0 z) ∂muF X x0 < ⊤ := by
    calc _ ≤ ∫⁻ z in FF \ cpt X x0 ⁻¹' U, (ENNReal.ofReal (2 * |K| ^ ((T : ℝ) - 1 / 2)) *
          ENNReal.ofReal (X.pnorm (G + T • Xa.L) f (cpt X x0 z) ^ 2 *
            (∑ k, X.pnorm Xa.L (Xa.w k) (cpt X x0 z) ^ 2) ^ (-(T : ℝ))) +
          ENNReal.ofReal (2 * |K| ^ ((T : ℝ) - 1 / 2) * C)) ∂muF X x0 :=
        setLIntegral_mono' (hF.1.diff hAo.measurableSet) hpt
      _ ≤ ∫⁻ z in FF, (ENNReal.ofReal (2 * |K| ^ ((T : ℝ) - 1 / 2)) *
          ENNReal.ofReal (X.pnorm (G + T • Xa.L) f (cpt X x0 z) ^ 2 *
            (∑ k, X.pnorm Xa.L (Xa.w k) (cpt X x0 z) ^ 2) ^ (-(T : ℝ))) +
          ENNReal.ofReal (2 * |K| ^ ((T : ℝ) - 1 / 2) * C)) ∂muF X x0 :=
        lintegral_mono_set fun z hz => hz.1
      _ = ENNReal.ofReal (2 * |K| ^ ((T : ℝ) - 1 / 2)) *
          ∫⁻ z in FF, ENNReal.ofReal (X.pnorm (G + T • Xa.L) f (cpt X x0 z) ^ 2 *
            (∑ k, X.pnorm Xa.L (Xa.w k) (cpt X x0 z) ^ 2) ^ (-(T : ℝ))) ∂muF X x0 +
          ENNReal.ofReal (2 * |K| ^ ((T : ℝ) - 1 / 2) * C) * muF X x0 FF := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_const]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfi,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (GlobalTheory.Up.DivInFFPf.muF_lt_top hM hfin ho hF)⟩
  show ∫⁻ z in FF, ENNReal.ofReal (‖f (cpt X x0 z) - g (cpt X x0 z)‖ ^ 2) * Wfree Xa Fl G T (cpt X x0 z)
    ∂muF X x0 < ⊤
  rw [lintegral_congr_ae hae]
  calc _ = ∫⁻ z in FF ∩ cpt X x0 ⁻¹' U ∪ FF \ cpt X x0 ⁻¹' U,
        phiW Xa Fl G T (fun x => f x - g x) (cpt X x0 z) ∂muF X x0 := by rw [Set.inter_union_sdiff]
    _ ≤ _ := lintegral_union_le _ _ _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨h1, h2⟩
end GlobalTheory.FreeWeightInFF
