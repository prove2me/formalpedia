-- Prove2me | solution 1 for UpperTheory.Gal.LocD.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:56:30.173816+00:00
-- url     : https://prove2.me/submissions/dd4b3af6-90cc-4d72-bb9d-fe8b2736d1f0

import Mathlib
import Definitions.hex_21.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_TracePow
import Definitions.hex_7c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwKerWhitCharReflect
import Definitions.hex_4c.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_HeckeRepresentationSatake
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_04.hex_73.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_ExistsStab
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e6.hex_79.Thm_Formalism_MainNotions_PrimeDegreeVariant_iota_equiv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_de.hex_86.Thm_GlobalTheory_CompanionTheory_PRep_WhitExact_twKer_whitChar_reflect
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_3b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_rho_apply
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ca.hex_46.Thm_GlobalTheory_RealWeil_exists_extend
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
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
import Theorems.hex_c9.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_iota_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_ef.hex_01.Thm_UpperTheory_V_Z_Tf_Orb_gLTop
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL ValuativeRel Matrix MeasureTheory UpperTheory.ConvolutionTheory.Loc MulAction
namespace UpperTheory.Gal.LocD
section Abstract
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
private theorem ker_isOpen {B : Subgroup G} {χ : B →* ℂˣ} {π : Representation ℂ G V} (hπ : IsSmooth π)
    {l : V →ₗ[ℂ] ℂ} (hl : l ≠ 0) (hb : ∀ (b : B) (v : V), l (π b v) = (χ b : ℂ) * l v) :
    IsOpen (χ.ker : Set B) := by
  obtain ⟨v₀, hv₀⟩ : ∃ v, l v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hl (LinearMap.ext h)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h1 : IsOpen ((↑) ⁻¹' {g : G | π g v₀ = v₀} : Set B) := (hπ v₀).preimage continuous_subtype_val
  refine Filter.mem_of_superset (h1.mem_nhds (by simp)) fun b hb' => ?_
  have h2 : π (b : G) v₀ = v₀ := hb'
  have h3 := hb b v₀
  rw [h2] at h3
  have h4 : (χ b : ℂ) = 1 := by
    have : ((χ b : ℂ) - 1) * l v₀ = 0 := by rw [sub_mul, ← h3]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hv₀
  exact Units.ext h4
private theorem rho_apply (B : Subgroup G) (χ : B →* ℂˣ) (g : G) (φ : indF B χ) (x : G) :
    ((rho B χ g φ : indF B χ) : G → ℂ) x = (φ : G → ℂ) (x * g) := rfl
private theorem rho_smooth (B : Subgroup G) (χ : B →* ℂˣ) : IsSmooth (rho B χ) := by
  intro φ
  obtain ⟨-, K, hK, hf⟩ := φ.2
  rw [isOpen_iff_mem_nhds]
  intro g (hg : rho B χ g φ = φ)
  have h1 : IsOpen ((fun x => g⁻¹ * x) ⁻¹' (K : Set G)) := hK.preimage (by fun_prop)
  refine Filter.mem_of_superset (h1.mem_nhds (by simp)) fun y hy => ?_
  have hy' : g⁻¹ * y ∈ K := hy
  show rho B χ y φ = φ
  refine Subtype.ext (funext fun x => ?_)
  rw [rho_apply]
  have h2 : (φ : G → ℂ) (x * y) = (φ : G → ℂ) (x * g) := by
    have := hf _ hy' (x * g)
    rw [← this]
    congr 1
    group
  rw [h2, ← rho_apply, hg]
private theorem iota_apply {B : Subgroup G} {χ : B →* ℂˣ} {π : Representation ℂ G V} (hπ : IsSmooth π)
    (l : V →ₗ[ℂ] ℂ) (hb : ∀ (b : B) (v : V), l (π b v) = (χ b : ℂ) * l v) (v : V) (g : G) :
    ((iota hπ l hb v : indF B χ) : G → ℂ) g = l (π g v) := rfl
private theorem iota_equiv {B : Subgroup G} {χ : B →* ℂˣ} {π : Representation ℂ G V} (hπ : IsSmooth π)
    (l : V →ₗ[ℂ] ℂ) (hb : ∀ (b : B) (v : V), l (π b v) = (χ b : ℂ) * l v) (g : G) (v : V) :
    iota hπ l hb (π g v) = rho B χ g (iota hπ l hb v) := by
  refine Subtype.ext (funext fun x => ?_)
  rw [rho_apply, iota_apply, iota_apply, map_mul, Module.End.mul_apply]
private theorem iota_inj {B : Subgroup G} {χ : B →* ℂˣ} {π : Representation ℂ G V} (hπ : IsSmooth π)
    (hirr : π.IsIrreducible) {l : V →ₗ[ℂ] ℂ} (hl : l ≠ 0)
    (hb : ∀ (b : B) (v : V), l (π b v) = (χ b : ℂ) * l v) : Function.Injective (iota hπ l hb) := by
  rw [← LinearMap.ker_eq_bot]
  let S : Subrepresentation π := ⟨LinearMap.ker (iota hπ l hb), fun g v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [iota_equiv, hv, map_zero]⟩
  rcases hirr.eq_bot_or_eq_top S with h | h
  · exact congrArg Subrepresentation.toSubmodule h
  · exfalso
    refine hl (LinearMap.ext fun v => ?_)
    have hv : v ∈ S.toSubmodule := by rw [h]; trivial
    have h0 : iota hπ l hb v = 0 := hv
    have := congrArg (fun φ : indF B χ => (φ : G → ℂ) 1) h0
    simpa [iota_apply] using this
end Abstract
end UpperTheory.Gal.LocD
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL ValuativeRel Matrix MeasureTheory UpperTheory.ConvolutionTheory.Loc MulAction
open UpperTheory UpperTheory.Gal UpperTheory.Gal.LocD
namespace UpperTheory.Gal.LocD
theorem _root_.solution : FunInv → GLCells → GLFacts → Core := by
  intro hF hC hG E _ _ _ _ n σ q hq V _ _ π hπ hirr A hA χ hχ l c hl hlb hlA
  obtain ⟨hBc, hNc, ⟨K, hKo, hKc, hKBK⟩, hθ, hs⟩ := hG E n
  obtain ⟨hsc, hsq, hsB, hsN⟩ := hs σ q hq
  obtain ⟨hlc, hsc2, ht2, -, -⟩ := UpperTheory.V.Z.Tf.Orb.gLTop E n
  haveI : TotallyDisconnectedSpace (GL (Fin n) E) := inferInstance
  have hχo : IsOpen (χ.ker : Set (borel E (Fin n))) := ker_isOpen hπ hl hlb
  set ι := iota hπ l hlb with hι
  have hinj : Function.Injective ι := iota_inj hπ hirr hl hlb
  have key : ∀ v g, ((ι (A v) : indF (borel E (Fin n)) χ) : GL (Fin n) E → ℂ) (sg σ g) = c * l (π g v) := by
    intro v g
    rw [hι, iota_apply, ← hA g v, hlA]
  refine ⟨fun hA0 hc => hA0 (LinearMap.ext fun v => ?_), fun ψ hψ hψσ v => ?_⟩
  · refine hinj ?_
    rw [LinearMap.zero_apply, map_zero]
    refine Subtype.ext (funext fun g => ?_)
    obtain ⟨g', rfl⟩ : ∃ g', sg σ g' = g := by
      obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := hq.pos; omega⟩
      refine ⟨(sg σ)^[r] g, ?_⟩
      have := hsq g
      rw [hr, Function.iterate_succ_apply'] at this
      exact this
    rw [key, hc, zero_mul]
    rfl
  · refine GlobalTheory.CompanionTheory.PRep.WhitExact.twKer_whitChar_reflect E ψ hψ n π (rho (borel E (Fin n)) χ) hπ
      (rho_smooth _ _) ι hinj (fun g v => iota_equiv hπ l hlb g v) _ ?_
    by_contra hnot
    obtain ⟨l₀, hne, hl₀⟩ := Submodule.exists_le_ker_of_notMem hnot
    obtain ⟨L, hL⟩ := LinearMap.exists_extend l₀
    have hLv : ∀ φ : indF (borel E (Fin n)) χ, L (φ : GL (Fin n) E → ℂ) = l₀ φ := fun φ =>
      LinearMap.congr_fun hL φ
    have heq : ∀ (u : unipB E (Fin n)), ∀ φ ∈ indF (borel E (Fin n)) χ,
        L (fun x => φ (x * u)) = ((whitChar ψ n u : ℂˣ) : ℂ) * L φ := by
      intro u φ hφ
      have h1 : rho (borel E (Fin n)) χ u ⟨φ, hφ⟩ - ((whitChar ψ n u : ℂˣ) : ℂ) • ⟨φ, hφ⟩ ∈
          twKer (rho (borel E (Fin n)) χ) (unipB E (Fin n)) (whitChar ψ n) :=
        Submodule.subset_span ⟨u, _, rfl⟩
      have h2 := hl₀ h1
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero, ← hLv, ← hLv] at h2
      exact h2
    have hinv := hF (GL (Fin n) E) (borel E (Fin n)) (unipB E (Fin n)) hBc hNc K hKo hKc hKBK (sg σ) q hq.pos hsc hsq hsB
      (fun u hu => sg_mem_unipB σ hu) (hC E n σ) χ (whitChar ψ n) hχo (hθ ψ hψ) hχ (hsN ψ hψσ) L heq
    have h3 := hinv _ (ι (A v)).2
    have h4 : ((ι (A v) : indF (borel E (Fin n)) χ) : GL (Fin n) E → ℂ) ∘ sg σ =
        ((c • ι v : indF (borel E (Fin n)) χ) : GL (Fin n) E → ℂ) := by
      funext g
      exact key v g
    rw [h4, hLv, hLv, map_smul, smul_eq_mul] at h3
    apply hne
    rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, ← h3]
    ring
end UpperTheory.Gal.LocD
