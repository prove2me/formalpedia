-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PolyNilGrad.exists_monic_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:56:21.48349+00:00
-- url     : https://prove2.me/submissions/03ed4d98-4761-4d9a-8c53-0926bb3ebb7b

import Mathlib
import Definitions.hex_36.hex_5f.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_AbsoluteL2Bound
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_13.hex_06.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_AffineGL_GenSpace
import Definitions.hex_66.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GlRelationsDerivativePreserved
import Definitions.hex_ef.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantCoefficientsExpansion
import Definitions.hex_a0.hex_16.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetBasis
import Definitions.hex_dc.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ConjQdet
import Definitions.hex_13.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PolynomialNilpotentPath
import Theorems.hex_49.hex_1c.Thm_GlobalTheory_CompanionTheory_PolyNilGrad_apply_mem_upperImg
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2e.hex_4a.Thm_Formalism_REAL_qDetCentral
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_f0.hex_d6.Thm_GlobalTheory_CapHC_glRel_restrict
import Theorems.hex_69.hex_a5.Thm_GlobalTheory_CompanionTheory_CTFin_CapComm_commute_qdet_of
import Theorems.hex_15.hex_06.Thm_GlobalTheory_CompanionTheory_Dblock_CentreBlocks_sumPoly_coeff
import Theorems.hex_03.hex_27.Thm_GlobalTheory_CompanionTheory_Dblock_CentreBlocks_sumPoly_eval
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_CompanionTheory_Dblock_CentreBlocks_sumPoly_monic
import Theorems.hex_fd.hex_8b.Thm_GlobalTheory_CompanionTheory_Dblock_CentreManyBlocks_isIntegral_coeff_of_shifted_prod
import Theorems.hex_41.hex_11.Thm_GlobalTheory_CompanionTheory_RgCOBlock_capelli_coef_commute
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_be.hex_24.Thm_GlobalTheory_T_capelliDet_block_levi_congr_mod_upperBlockIdeal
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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



set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolyNilGrad
open Formalism.REAL (GlRel qdet)
open GlobalTheory.SmGL (stdBlocks modExp blk)
open GlobalTheory.CompanionTheory.Dblock.CentreBlocks (sumPoly sumPoly_monic sumPoly_coeff sumPoly_eval)
open GlobalTheory.CompanionTheory.Dblock.CentreManyBlocks (isIntegral_coeff_of_shifted_prod)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {c N : ℕ}
namespace GlobalTheory.CompanionTheory.PolyNilGrad
theorem _root_.solution (n : Fin c → ℕ) (h : ∑ i, n i = N) (Xf : Fin N → Fin N → Module.End ℂ V)
    (hX : GlRel Xf) (Pc : ℂ → ℂ)
    (hP : ∀ Y : ℂ, ∃ k : ℕ, (qdet Xf (Y + ((N : ℂ) - 1) / 2) - Pc Y • (1 : Module.End ℂ V)) ^ k = 0)
    (r : Fin c → ℂ) :
    ∃ q : ℂ[X], q.Monic ∧ ∀ x : V, aeval (∑ i, r i • ∑ p : Fin (n i),
      Xf (stdBlocks n h ⟨i, p⟩) (stdBlocks n h ⟨i, p⟩)) q x ∈ upperImg n h Xf := by
  classical
  let Xi : ∀ i, Fin (n i) → Fin (n i) → Module.End ℂ V :=
    fun i p q => Xf (stdBlocks n h ⟨i, p⟩) (stdBlocks n h ⟨i, q⟩)
  have hinj : ∀ i : Fin c, Function.Injective fun p : Fin (n i) => stdBlocks n h ⟨i, p⟩ :=
    fun i => (stdBlocks n h).injective.comp sigma_mk_injective
  have hne : ∀ (i j : Fin c) (p : Fin (n i)) (r : Fin (n j)), i ≠ j →
      stdBlocks n h ⟨i, p⟩ ≠ stdBlocks n h ⟨j, r⟩ := by
    intro i j p r hij e
    exact hij (congrArg Sigma.fst ((stdBlocks n h).injective e))
  have hglr : ∀ i, GlRel (Xi i) := fun i => GlobalTheory.CapHC.glRel_restrict hX _ (hinj i)
  have hcm : ∀ i j, i ≠ j → ∀ p q r v, Commute (Xi i p q) (Xi j r v) := by
    intro i j hij p q r v
    have := hX (stdBlocks n h ⟨i, p⟩) (stdBlocks n h ⟨i, q⟩) (stdBlocks n h ⟨j, r⟩) (stdBlocks n h ⟨j, v⟩)
    rw [if_neg (hne _ _ _ _ hij), if_neg (hne _ _ _ _ (Ne.symm hij)), sub_self] at this
    exact sub_eq_zero.1 this
  obtain ⟨a, ha1, hform, htr, hcomm⟩ := GlobalTheory.CompanionTheory.RgCOBlock.capelli_coef_commute V c n Xi hglr hcm
  let s : Set (Module.End ℂ V) := Set.range fun p : Fin c × ℕ => a p.1 p.2
  have hcs : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact (hcomm _ _ _ _).eq
  letI : CommRing (Algebra.adjoin ℂ s) := Algebra.adjoinCommRingOfComm ℂ hcs
  let I := upperImg n h Xf
  let Yd : Ideal (Algebra.adjoin ℂ s) :=
    { carrier := {x | ∀ F, (x : Module.End ℂ V) F ∈ I}
      add_mem' := fun {x y} hx hy F => by
        simpa using I.add_mem (hx F) (hy F)
      zero_mem' := fun F => by simp
      smul_mem' := fun b x hx F => by
        show ((b * x : Algebra.adjoin ℂ s) : Module.End ℂ V) F ∈ I
        rw [mul_comm, Subalgebra.coe_mul, Module.End.mul_apply]
        exact hx _ }
  let π := Ideal.Quotient.mkₐ ℂ Yd
  have hamem : ∀ i k, a i k ∈ Algebra.adjoin ℂ s := fun i k => Algebra.subset_adjoin ⟨(i, k), rfl⟩
  have hRmem : ∀ i t, qdet (Xi i) t ∈ Algebra.adjoin ℂ s := fun i t => by
    rw [hform]
    exact sum_mem fun k _ => Subalgebra.smul_mem _ (hamem i k) _
  let Pp : Fin c → (Algebra.adjoin ℂ s ⧸ Yd)[X] := fun i =>
    sumPoly (fun k => π ⟨a i k, hamem i k⟩) (n i)
  have hPm : ∀ i, (Pp i).Monic := fun i => sumPoly_monic _ _ (by
    have : (⟨a i (n i), hamem i (n i)⟩ : Algebra.adjoin ℂ s) = 1 := Subtype.ext (ha1 i)
    simp only [this, map_one])
  have hPev : ∀ i (t : ℂ), (Pp i).eval (algebraMap ℂ _ t) = π ⟨qdet (Xi i) t, hRmem i t⟩ := by
    intro i t
    have : (⟨qdet (Xi i) t, hRmem i t⟩ : Algebra.adjoin ℂ s)
        = ∑ k ∈ Finset.range (n i + 1), t ^ k • (⟨a i k, hamem i k⟩ : Algebra.adjoin ℂ s) :=
      Subtype.ext (by simp [hform])
    rw [this, map_sum, sumPoly_eval]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Algebra.smul_def, map_pow, mul_comm]
  let φ : Algebra.adjoin ℂ s →* Module.End ℂ V :=
    { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let sh : Fin c → ℂ := fun i => ((n i : ℂ) - 1) / 2 - (modExp (fun i => Fin (n i)) i : ℂ) / 2
  have hDR : ∀ v i t, Commute (qdet Xf v) (qdet (Xi i) t) := fun v i t =>
    GlobalTheory.CompanionTheory.CTFin.CapComm.commute_qdet_of (fun p q => Formalism.REAL.qDetCentral _ _ Xf hX v _ _) t
  have hprod : ∀ u : ℂ, IsIntegral ℂ
      (∏ i ∈ Finset.univ, (Pp i).eval (algebraMap ℂ (Algebra.adjoin ℂ s ⧸ Yd) (u + sh i))) := by
    intro u
    let b : Algebra.adjoin ℂ s := ∏ i, ⟨qdet (Xi i) (u + sh i), hRmem i _⟩
    have hb : (b : Module.End ℂ V) = (List.ofFn fun i => qdet (Xi i) (u + sh i)).prod := by
      show φ (∏ i, (⟨qdet (Xi i) (u + sh i), hRmem i _⟩ : Algebra.adjoin ℂ s)) = _
      rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
      rfl
    have hval : ∏ i ∈ Finset.univ, (Pp i).eval (algebraMap ℂ (Algebra.adjoin ℂ s ⧸ Yd) (u + sh i)) = π b := by
      simp_rw [hPev]
      rw [← map_prod]
    obtain ⟨k, hk⟩ := hP u
    set D := qdet Xf (u + ((N : ℂ) - 1) / 2) with hD
    have hspan := GlobalTheory.T.capelliDet_block_levi_congr_mod_upperBlockIdeal (Module.End ℂ V) n h Xf hX u
    have hspan' : D - (b : Module.End ℂ V) ∈ Submodule.span ℂ {y : Module.End ℂ V | ∃ (p q : Fin N) (w : Module.End ℂ V),
        blk (stdBlocks n h) p < blk (stdBlocks n h) q ∧ y = Xf p q * w} := by
      rw [hb]
      simpa only [sh, Xi, add_sub_assoc] using hspan
    have hDb : Commute D (b : Module.End ℂ V) := by
      rw [hb]
      exact Commute.list_prod_right _ _ (fun y hy => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
        exact hDR _ _ _)
    let Fb : Module.End ℂ V := (b : Module.End ℂ V) - Pc u • 1
    let Dz : Module.End ℂ V := D - Pc u • 1
    have hs : ∀ z : Module.End ℂ V, Commute z (Pc u • (1 : Module.End ℂ V)) :=
      fun z => (Commute.one_right z).smul_right _
    have hc : Commute Fb Dz :=
      (hDb.symm.sub_right (hs _)).sub_left ((hs D).symm.sub_right (hs _))
    have hpow : (b - algebraMap ℂ _ (Pc u)) ^ k ∈ Yd := by
      intro x
      have e1 : (((b - algebraMap ℂ (Algebra.adjoin ℂ s) (Pc u)) ^ k : Algebra.adjoin ℂ s) : Module.End ℂ V) = Fb ^ k := by
        simp [Fb, Algebra.algebraMap_eq_smul_one]
      have e2 := hc.mul_geom_sum₂ k
      rw [show Dz ^ k = 0 from hk, sub_zero] at e2
      rw [e1, ← e2]
      have e3 : Fb - Dz = -(D - (b : Module.End ℂ V)) := by simp [Fb, Dz]
      rw [e3, Module.End.mul_apply, LinearMap.neg_apply]
      exact I.neg_mem (apply_mem_upperImg n h Xf hspan' _)
    rw [hval]
    refine ⟨(X - C (Pc u)) ^ k, (monic_X_sub_C _).pow k, ?_⟩
    have e4 : π ((b - algebraMap ℂ _ (Pc u)) ^ k) = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hpow
    rw [map_pow, map_sub, AlgHom.commutes] at e4
    simp only [eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]
    exact e4
  have hcoef := isIntegral_coeff_of_shifted_prod Pp sh Finset.univ (fun i _ => hPm i) hprod
  have htrace : ∀ i, ∃ hm : (∑ p, Xi i p p) ∈ Algebra.adjoin ℂ s, IsIntegral ℂ (π ⟨∑ p, Xi i p p, hm⟩) := by
    intro i
    by_cases h0 : 1 ≤ n i
    · have e : ∑ p, Xi i p p = a i (n i - 1) + (((n i : ℂ) * ((n i : ℂ) - 1) / 2)) • (1 : Module.End ℂ V) := by
        rw [htr i h0]; abel
      have hm : (∑ p, Xi i p p) ∈ Algebra.adjoin ℂ s := by
        rw [e]
        exact add_mem (hamem _ _) (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
      refine ⟨hm, ?_⟩
      have e2 : (⟨∑ p, Xi i p p, hm⟩ : Algebra.adjoin ℂ s) =
          ⟨a i (n i - 1), hamem _ _⟩ + algebraMap ℂ _ ((n i : ℂ) * ((n i : ℂ) - 1) / 2) :=
        Subtype.ext (by simp [e, Algebra.algebraMap_eq_smul_one])
      rw [e2, map_add, AlgHom.commutes]
      refine IsIntegral.add ?_ isIntegral_algebraMap
      have := hcoef i (Finset.mem_univ i) (n i - 1)
      simp only [Pp, sumPoly_coeff] at this
      rwa [if_pos (by omega)] at this
    · have hz : n i = 0 := by omega
      have hE : IsEmpty (Fin (n i)) := by rw [hz]; infer_instance
      have e : ∑ p, Xi i p p = 0 := Finset.sum_of_isEmpty _
      have hm : (∑ p, Xi i p p) ∈ Algebra.adjoin ℂ s := by rw [e]; exact zero_mem _
      refine ⟨hm, ?_⟩
      have e2 : (⟨∑ p, Xi i p p, hm⟩ : Algebra.adjoin ℂ s) = 0 := Subtype.ext e
      rw [e2, map_zero]
      exact isIntegral_zero
  choose hm hI using htrace
  let Tb : Algebra.adjoin ℂ s := ∑ i, r i • (⟨∑ p, Xi i p p, hm i⟩ : Algebra.adjoin ℂ s)
  have hTb : (Tb : Module.End ℂ V) = ∑ i, r i • ∑ p : Fin (n i),
      Xf (stdBlocks n h ⟨i, p⟩) (stdBlocks n h ⟨i, p⟩) := by
    simp [Tb, Xi]
  have hint : IsIntegral ℂ (π Tb) := by
    simp only [Tb, map_sum, map_smul]
    exact IsIntegral.sum _ fun i _ => (hI i).smul _
  obtain ⟨q, hqm, hq0⟩ := hint
  refine ⟨q, hqm, fun x => ?_⟩
  rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem] at hq0
  have := hq0 x
  rwa [Polynomial.aeval_subalgebra_coe, hTb] at this
end GlobalTheory.CompanionTheory.PolyNilGrad
