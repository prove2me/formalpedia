-- Prove2me | solution 1 for GlobalTheory.Ker.Model.exists_ctx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:56:51.774971+00:00
-- url     : https://prove2.me/submissions/5cf32796-c95f-4b3f-9357-75b425985743

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_27.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplecticBasisOfSelfD
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_71.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_PolarizationScalarImPos
import Theorems.hex_5f.hex_2d.Thm_GlobalTheory_Ker_Model_exists_stdChar
import Theorems.hex_cf.hex_fa.Thm_GlobalTheory_Ker_Model_mem_latA
import Theorems.hex_a6.hex_8c.Thm_GlobalTheory_Ker_Model_AA_fg
import Theorems.hex_9a.hex_c6.Thm_GlobalTheory_Ker_Model_latA_span
import Theorems.hex_66.hex_c9.Thm_GlobalTheory_Ker_Model_exists_den
import Theorems.hex_93.hex_6f.Thm_GlobalTheory_Ker_Model_herm_diag
import Theorems.hex_b2.hex_00.Thm_GlobalTheory_Ker_Model_selfD
import Theorems.hex_8c.hex_e4.Thm_GlobalTheory_Ker_Model_polarization_scalar_im_pos
import Theorems.hex_7c.hex_1c.Thm_GlobalTheory_Ker_Model_sp_gram
import Theorems.hex_e8.hex_8a.Thm_Formalism_BasicNotions_factEmb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
import Theorems.hex_96.hex_ea.Thm_Formalism_L2_Pj_cmHost_imaginaryGenerator_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_90.hex_13.Thm_Formalism_Q3_cc_mul
import Theorems.hex_2c.hex_78.Thm_Formalism_UG_P_herm_diag
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_45.hex_5e.Thm_GlobalTheory_DualPairCompare_exists_infFam
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_FlagData_exists_data
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_Harm_dotPairing_apply
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_Harm_letterEquiv_symm_xVar
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_Harm_letterEquiv_symm_yVar
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_34.hex_d6.Thm_GlobalTheory_Ker_exists_symplectic_basis_of_selfD
import Theorems.hex_b4.hex_33.Thm_GlobalTheory_SemicharIndep_cc_mul
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_71.hex_8b.Thm_GlobalTheory_StdRat_tauE_cm
import Theorems.hex_34.hex_23.Thm_GlobalTheory_StdRat_tauE_injective
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_88.hex_fd.Thm_GlobalTheory_latMinkowski
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_be.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_cc_mul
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
import Theorems.hex_99.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_FD_IntegralTraceNormBounds_cc_mul
import Theorems.hex_ce.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_FD_cc_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_a6.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_cc_mul
import Theorems.hex_8b.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_int_cc
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Harm.dotPairing_apply
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_xVar
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_yVar
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.pairingMatrix_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Ker.Model
theorem _root_.solution (D : D7) (n p q : ℕ) (hn : Even n) :
    ∃ C : Ctx (sp D n 0) (sp D p q), C.X.p0 = p ∧ C.q0 = q ∧ C.X.Λ = latA D (p + q) ∧ C.IsB fun _ => 1 := by
  classical
  have hP := Formalism.IndefR.Fin.factPrincipalDatum
  obtain ⟨ψ, hψ⟩ := exists_stdChar D
  obtain ⟨θ, hθ⟩ := GlobalTheory.DualPairCompare.exists_infFam D
  have hc : ∀ σ : D.host.E →+* ℂ, ComplexEmbedding.conjugate (ComplexEmbedding.conjugate σ) = σ :=
    fun σ => star_star σ
  let c : D.what₂.Tau → (D.host.E →+* ℂ) := fun τ => ComplexEmbedding.conjugate (tauE D τ)
  have hci : Function.Injective c := fun a b h => GlobalTheory.StdRat.tauE_injective D (by
    have := congrArg ComplexEmbedding.conjugate h
    rwa [hc, hc] at this)
  have hmem : ∀ σ, σ ∈ Finset.univ.image c ↔ ∃ τ, tauE D τ = ComplexEmbedding.conjugate σ := fun σ => by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun τ => ⟨fun h => by rw [← h, hc], fun h => by simp only [c]; rw [h, hc]⟩
  have hsg : ∀ (σ : D.host.E →+* ℂ) (a : Fin (p + q)),
      σ (Examples₂.sgn (decide (p ≤ (a : ℕ)))) = ((FD.sgn p (a : ℕ) : ℝ) : ℂ) := fun σ a => by
    unfold Examples₂.sgn FD.sgn
    by_cases h : p ≤ (a : ℕ)
    · simp [h, not_lt.2 h]
    · simp [h, not_le.1 h]
  have hξ : cc D.host.xi0 = -D.host.xi0 := by
    obtain ⟨τ⟩ : Nonempty D.what₂.Tau := by
      by_contra h0
      have := GlobalTheory.StdRat.tauE_cm D D.host.φ₀
      exact (this.not.1 (fun ⟨τ, _⟩ => h0 ⟨τ⟩)) (fun ⟨τ, _⟩ => h0 ⟨τ⟩)
    have h1 : tauE D τ D.host.sqrtMinusD = Complex.I * (Real.sqrt D.host.d : ℝ) :=
      ((factEmb D.R D.host).2 _).2 (D.eTau τ).2
    have h2 : cc D.host.sqrtMinusD = -D.host.sqrtMinusD := by
      apply (tauE D τ).injective
      rw [cc, IsCMField.complexEmbedding_complexConj, map_neg, h1]
      simp
    rw [cc] at h2
    rw [cc, Host.xi0, map_div₀, map_mul, h2, map_natCast, map_neg, map_one, mul_neg, div_neg]
  obtain ⟨N, hN, hNi⟩ := exists_den D
  obtain ⟨k, hk, hki⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ D.host.E).2
    (Algebra.IsAlgebraic.isAlgebraic D.host.xi0)).exists_integral_multiple
  have hk' : IsIntegral ℤ ((k.natAbs : D.host.E) * D.host.xi0) := by
    rw [zsmul_eq_mul] at hki
    rcases Int.natAbs_eq k with h | h
    · rw [h] at hki
      simpa only [Int.cast_natCast] using hki
    · rw [h] at hki
      simpa only [Int.cast_neg, Int.cast_natCast, neg_mul, neg_neg] using hki.neg
  obtain ⟨X, hΨ, hG, hp, hΛ, -, hκ, -⟩ := GlobalTheory.FlagData.exists_data GlobalTheory.latMinkowski D.host.E (p + q) p 3
    (3 * (k.natAbs * (N * N))) (Finset.univ.image c)
    (Matrix.diagonal fun a : Fin (p + q) => Examples₂.sgn (decide (p ≤ (a : ℕ)))) (latA D (p + q))
    D.host.xi0 (2 * D.host.xi0)
    (fun σ => by rw [hmem, hmem, hc, GlobalTheory.StdRat.tauE_cm D σ, not_not])
    (fun a b => by
      by_cases h : a = b
      · subst h
        rw [Matrix.diagonal_apply_eq, cc]
        exact Examples₂.map_sgn (IsCMField.complexConj D.host.E : D.host.E →+* D.host.E) _
      · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h), cc, map_zero])
    (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun a _ => Examples₂.sgn_ne_zero _)
    (Nat.le_add_right p q)
    (fun σ _ => ⟨1, by simp, by
      ext a b
      simp only [FD.gram, hermC, FD.col, Matrix.of_apply, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases h : a = b
      · subst h
        simp [apply_ite, hsg]
      · simp [apply_ite, h, Ne.symm h]⟩)
    (Submodule.fg_pi fun _ => AA_fg D) (latA_span D _) le_rfl hξ (cmHost_imaginaryGenerator_ne_zero hP D) (Or.inl rfl)
    (fun σ hσ => by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hσ
      have := polarization_scalar_im_pos D τ
      simp only [c, ComplexEmbedding.conjugate_coe_eq, map_mul, map_ofNat, Complex.mul_im, Complex.conj_im]
      norm_num
      exact this)
    (by have := Int.natAbs_pos.2 hk; positivity)
    (fun x hx y hy => by
      rw [mem_latA] at hx hy
      rw [herm_diag, Finset.mul_sum]
      refine IsIntegral.sum _ fun a _ => ?_
      have h2 : IsIntegral ℤ (2 : D.host.E) := by exact_mod_cast isIntegral_natCast (R := ℤ) (B := D.host.E) 2
      have h3 : IsIntegral ℤ (Examples₂.sgn (decide (p ≤ (a : ℕ))) : D.host.E) := by
        unfold Examples₂.sgn; split_ifs
        · exact isIntegral_one.neg
        · exact isIntegral_one
      have h4 := PullbackSections.PfModelLatA.int_cc D (hNi _ (hy a))
      have := ((h2.mul hk').mul ((hNi _ (hx a)).mul h3)).mul h4
      have e : ((3 * (k.natAbs * (N * N)) : ℕ) : D.host.E) / ((3 : ℕ) : D.host.E) * (2 * D.host.xi0) *
          (x a * Examples₂.sgn (decide (p ≤ (a : ℕ))) * cc (y a)) =
          2 * ((k.natAbs : D.host.E) * D.host.xi0) * ((N : D.host.E) * x a * Examples₂.sgn (decide (p ≤ (a : ℕ)))) *
            cc ((N : D.host.E) * y a) := by
        rw [Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (by norm_num)), PullbackSections.PfModelLatA.cc_mul,
          show cc (N : D.host.E) = N from map_natCast _ _, Nat.cast_mul, Nat.cast_mul]
        ring
      rw [e]
      exact this)
  obtain ⟨g, bas, idx, hb⟩ := GlobalTheory.Ker.exists_symplectic_basis_of_selfD _ _ X (selfD D X _ hG hΛ hκ)
  let e : D.what₂.Tau ≃ X.Ψ := Equiv.ofBijective (fun τ => ⟨c τ, hΨ ▸ Finset.mem_image_of_mem c (Finset.mem_univ τ)⟩)
    ⟨fun a b h => hci (congrArg Subtype.val h), fun σ => by
      obtain ⟨τ, -, h⟩ := Finset.mem_image.1 (hΨ ▸ σ.2 : σ.1 ∈ Finset.univ.image c)
      exact ⟨τ, Subtype.ext h⟩⟩
  let m : Match (sp D n 0) (sp D p q) X :=
    { gS := by
        refine (sp_gram D n 0).trans ?_
        show _ = (1 : Matrix (Fin (n + 0)) (Fin (n + 0)) D.host.E)
        rw [← Matrix.diagonal_one]
        congr 1
        funext i
        have : ¬ n ≤ (i : ℕ) := not_le.2 i.2
        simp [Examples₂.sgn, this]
      gT := by rw [sp_gram, hG]; exact (Matrix.diagonal_transpose _).symm
      e := e
      e_emb := fun _ => rfl
      ka := hκ }
  refine ⟨⟨ψ, hψ, θ, hθ, X, m, g, q, by rw [hp]; rfl, bas, idx, hb, hn⟩, hp, rfl, hΛ, fun τ => ?_⟩
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, gramAt, sp_gram]
  show (Matrix.diagonal fun a : Fin (p + q) => Examples₂.sgn (decide (p ≤ (a : ℕ)))).map (tauE D τ) = sgnM X
  rw [sgnM, hp]
  ext a b
  by_cases h : a = b
  · subst h
    rw [Matrix.map_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hsg]
  · rw [Matrix.map_apply, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero]
end GlobalTheory.Ker.Model
