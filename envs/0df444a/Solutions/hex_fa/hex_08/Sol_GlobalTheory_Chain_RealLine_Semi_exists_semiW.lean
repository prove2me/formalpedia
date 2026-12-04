-- Prove2me | solution 1 for GlobalTheory.Chain.RealLine.Semi.exists_semiW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:17:25.153031+00:00
-- url     : https://prove2.me/submissions/31aae765-0a74-4db0-a8bc-2cb50fd45256

import Mathlib
import Definitions.hex_8c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqMulProdOfPartial
import Definitions.hex_27.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesPureInnerProductsTensorProduct
import Definitions.hex_12.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubstitutionTotalDegreeLe
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealIntertwinerContractionOnePlace
import Theorems.hex_2e.hex_1d.Thm_GlobalTheory_Chain_RealLine_Semi_actT_tprod
import Theorems.hex_06.hex_1f.Thm_GlobalTheory_Chain_RealLine_Semi_ellT_right
import Theorems.hex_cc.hex_45.Thm_GlobalTheory_Chain_RealLine_Semi_inclT_update
import Theorems.hex_dc.hex_a8.Thm_GlobalTheory_Chain_RealLine_Semi_exists_ctr
import Theorems.hex_cc.hex_e1.Thm_GlobalTheory_Chain_RealLine_Semi_conj_compact
import Theorems.hex_b3.hex_12.Thm_GlobalTheory_Chain_RealLine_Semi_elt_unit
import Theorems.hex_4a.hex_e2.Thm_GlobalTheory_Chain_RealLine_Semi_one_compact
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_e5.hex_05.Thm_GlobalTheory_Chain_RealIt_SubstDeg_totalDegree_subst_le
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealLine
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.RealLine GlobalTheory.Chain.RealLine.Semi
open GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
namespace GlobalTheory.Chain.RealLine.Semi
theorem _root_.solution : ∀ (D : D7) (V W : HSp D) (S S' : D.what₂.Tau → SPar) (M : DSModel V S) (M' : DSModel W S') (θ : InfFam D) (ψ : AddChar (AF D.host.F) ℂ) (ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)) (f : WO V W → ℂ) (τ : D.what₂.Tau) (aS aT : ℚ) (It : PolF D W.rank V.rank →ₗ[ℂ] SmT M' →ₗ[ℂ] SmT M) [DecidableEq D.what₂.Tau], IsInfFam θ → GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.CompactFock ψ θ M M' ω f τ aS aT → GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.LieFock ψ θ M M' ω f τ aS aT → IsItW θ M M' ω (ptOf ψ θ M M' f) It → ∀ (v : M'.Vec) (w : ∀ ρ, M.H ρ), ∃ A : PolF D W.rank V.rank →ₗ[ℂ] M'.sm τ →ₗ[ℂ] M.H τ, SemiW M M' τ aS aT A ∧ ∀ φ y u, ⟪u, A φ y⟫_ℂ = ellT M (Function.update w τ u) (inclT M (It φ (PiTensorProduct.tprod ℂ (Function.update v τ y)))) := by
  intro D V W S S' M M' θ ψ ω f τ aS aT It _ hθ hC hL hI v w
  obtain ⟨c, hc, hcg⟩ := exists_ctr M τ w
  rcases hI with ⟨_, hbdd, hK, hX, hK', hX'⟩
  have hlin : ∀ (d : ℂ) (Q : PolF D W.rank V.rank), ptOf ψ θ M M' f (d • Q) = d • ptOf ψ θ M M' f Q :=
    fun d Q => by
      unfold ptOf
      exact LinearMap.map_smul _ d Q
  let T : M'.sm τ →ₗ[ℂ] SmT M' := (PiTensorProduct.tprod ℂ).toLinearMap v τ
  let A : PolF D W.rank V.rank →ₗ[ℂ] M'.sm τ →ₗ[ℂ] M.H τ := (It.compr₂ (c ∘ₗ inclT M)).compl₂ T
  have hA : ∀ φ y, A φ y = c (inclT M (It φ (PiTensorProduct.tprod ℂ (Function.update v τ y)))) :=
    fun _ _ => rfl
  refine ⟨A, ⟨?_, ?_, ?_, ?_, ?_⟩, fun φ y u => by rw [hA, hc]⟩
  · intro φ u
    obtain ⟨c0, hc0⟩ := hbdd φ (Function.update w τ u)
    refine ⟨c0 * ∏ ρ ∈ Finset.univ.erase τ, ‖(v ρ : M'.H ρ)‖, fun y => ?_⟩
    have hy := hc0 (Function.update v τ y)
    have e : ∏ ρ ∈ Finset.univ.erase τ, ‖((Function.update v τ y ρ : M'.sm ρ) : M'.H ρ)‖ =
        ∏ ρ ∈ Finset.univ.erase τ, ‖(v ρ : M'.H ρ)‖ :=
      Finset.prod_congr rfl fun ρ hρ => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hρ)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ τ), Function.update_self, e] at hy
    rw [hA, hc]
    refine hy.trans (le_of_eq ?_)
    ring
  · intro h hh φ
    obtain ⟨x, y, -, -, hcf⟩ := hC
    have hg := conj_compact M τ hh
    have h1 := hcf h hh 1 (one_compact _) φ
    rw [elt_unit hθ M' τ] at h1
    refine ⟨(GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.signBlockDeterminant (M.ε τ) true h ^ x true * GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.signBlockDeterminant (M.ε τ) false h ^ x false *
        (GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.signBlockDeterminant (M'.ε τ) true 1 ^ y true * GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.signBlockDeterminant (M'.ε τ) false 1 ^ y false)) •
      GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.subst τ (M.ε τ) (M'.ε τ) (h.map (starRingEnd ℂ)) 1 φ,
      (MvPolynomial.totalDegree_smul_le _ _).trans
        (GlobalTheory.Chain.RealIt.SubstDeg.totalDegree_subst_le D _ _ τ _ _ _ _ φ), fun z => ?_⟩
    have hpt := (hlin _ _).trans h1.symm
    rw [hA, hA, hK τ _ hg.1 φ _ hpt, hcg, hg.2]
  · intro k hk φ
    obtain ⟨x, y, -, -, hcf⟩ := hC
    have hg := conj_compact M' τ hk
    have h1 := hcf 1 (one_compact _) k hk φ
    rw [elt_unit hθ M τ] at h1
    refine ⟨(GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.signBlockDeterminant (M.ε τ) true 1 ^ x true * GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.signBlockDeterminant (M.ε τ) false 1 ^ x false *
        (GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.signBlockDeterminant (M'.ε τ) true k ^ y true * GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.signBlockDeterminant (M'.ε τ) false k ^ y false)) •
      GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.subst τ (M.ε τ) (M'.ε τ) ((1 : Matrix (Fin V.rank) (Fin V.rank) ℂ).map
        (starRingEnd ℂ)) k φ,
      (MvPolynomial.totalDegree_smul_le _ _).trans
        (GlobalTheory.Chain.RealIt.SubstDeg.totalDegree_subst_le D _ _ τ _ _ _ _ φ), fun y₁ y₂ hy => ?_⟩
    have hpt := (hlin _ _).trans h1.symm
    have hincl : inclT M' (PiTensorProduct.tprod ℂ (Function.update v τ y₂)) =
        actT M' τ ((M'.fr τ)⁻¹ * k * M'.fr τ) (inclT M' (PiTensorProduct.tprod ℂ (Function.update v τ y₁))) := by
      rw [inclT_update, inclT_update, actT_tprod, Function.update_idem, Function.update_self, hg.2, ← hy]
    rw [hA, hA, hK' τ _ hg.1 φ _ _ _ hpt hincl]
  · intro X hXm φ y u
    have e : srcOp M M' τ aT X φ = GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.fockS τ (M.ε τ) (M'.ε τ)
        ((M.fr τ * X * (M.fr τ)⁻¹).map (starRingEnd ℂ)) φ - ((aT : ℂ) * X.trace) • φ := by
      simp [srcOp, sub_eq_add_neg]
    have hder : ∀ z, HasDerivAt (fun t : ℝ => ω (oneP θ V τ X t, 1) (ptOf ψ θ M M' f φ) z)
        (ptOf ψ θ M M' f (srcOp M M' τ aT X φ) z) 0 := fun z => by
      rw [e]
      exact hL.1 X hXm φ z
    have h2 := hX τ X hXm φ _ hder (PiTensorProduct.tprod ℂ (Function.update v τ y)) (Function.update w τ u)
    convert h2 using 1
    · funext t
      rw [hA, ← hcg, hc]
    · rw [hA, hc]
  · intro Y hY φ y y' hy
    have e : tgtOp M M' τ aS Y φ = GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.fockT τ (M.ε τ) (M'.ε τ) (M'.fr τ * Y * (M'.fr τ)⁻¹) φ +
        ((aS : ℂ) * Y.trace) • φ := by
      simp [tgtOp]
    have hder : ∀ z, HasDerivAt (fun t : ℝ => ω (1, oneP θ W τ Y t) (ptOf ψ θ M M' f φ) z)
        (ptOf ψ θ M M' f (tgtOp M M' τ aS Y φ) z) 0 := fun z => by
      rw [e]
      exact hL.2 Y hY φ z
    have hD : DerT M' τ Y (PiTensorProduct.tprod ℂ (Function.update v τ y))
        (PiTensorProduct.tprod ℂ (Function.update v τ y')) := by
      unfold DerT
      intro w'
      rw [inclT_update, inclT_update, ellT_right]
      have e2 : ∀ t : ℝ, ellT M' w' (actT M' τ (NormedSpace.exp (t • Y))
          (PiTensorProduct.tprod ℂ (Function.update (fun ρ => (v ρ : M'.H ρ)) τ (y : M'.H τ)))) =
            ⟪w' τ, M'.rep τ (NormedSpace.exp (t • Y)) y⟫_ℂ * ∏ ρ ∈ Finset.univ.erase τ, ⟪w' ρ, (v ρ : M'.H ρ)⟫_ℂ :=
        fun t => by rw [actT_tprod, Function.update_idem, Function.update_self, ellT_right]
      simp only [e2]
      have h3 := ((((innerSL ℂ (w' τ)).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hy).mul_const
        (∏ ρ ∈ Finset.univ.erase τ, ⟪w' ρ, (v ρ : M'.H ρ)⟫_ℂ)
      simpa [Function.comp_def] using h3
    have h4 := hX' τ Y hY φ _ _ _ hder hD
    have h5 := congrArg (fun z => c (inclT M z)) h4
    simpa [hA] using h5
end GlobalTheory.Chain.RealLine.Semi
