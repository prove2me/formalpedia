-- Prove2me | solution 1 for GlobalTheory.FixLeftSchA.smallAct_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T05:23:25.229018+00:00
-- url     : https://prove2.me/submissions/6cbb8b88-6726-4a66-b17c-0028cce95a56

import Mathlib
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_81.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffListProdMat
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleIsotropicTowerStepTen
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneLocalFactor
import Definitions.hex_11.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTwoLaws
import Definitions.hex_9a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentQuotientUnitVolumeStatement
import Definitions.hex_c5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetSmoothModerateGrowth
import Definitions.hex_36.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMulRight
import Definitions.hex_79.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantOfIsSkew
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentSiegelSetIff
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTowerDescentConvergentStatement
import Definitions.hex_8b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryIffGroupPointsStatement
import Definitions.hex_64.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFactorizableApproximation
import Definitions.hex_82.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallUnitaryPreservesSchwartzSupport
import Definitions.hex_32.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupFixingSchwartz
import Theorems.hex_10.hex_5c.Thm_GlobalTheory_FixLeftSchA_act_sub_left
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_sub
import Theorems.hex_ea.hex_4b.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_sub
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_bd.hex_54.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_c5.hex_13.Thm_GlobalTheory_ArchLineCont_continuous_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_a8.hex_92.Thm_GlobalTheory_DoublingEv_IsTame_comp
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a8.hex_58.Thm_GlobalTheory_JetConj_JetRel_sub
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_44.hex_78.Thm_GlobalTheory_LeviFactor_FinFixed_comp
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_29.hex_62.Thm_GlobalTheory_Orb_IsSmoothRealFam_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_04.hex_80.Thm_GlobalTheory_WeilSmallAct_eq_fin_add_infOne_mul
import Theorems.hex_7d.hex_6c.Thm_GlobalTheory_WeilSmallAct_fst_eq_zero_of_infOne_mul
import Theorems.hex_8a.hex_02.Thm_GlobalTheory_WeilSmallAct_infOne_smul_sub_one
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
import Theorems.hex_31.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_sub
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar GlobalTheory.ThK.TowerInt
open GlobalTheory.ThK.LiftConst GlobalTheory.ThK.SplitInv GlobalTheory.ThKLiftCusp GlobalTheory.ThK.SquareIntegrability
noncomputable section
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.FixLeftSchA
open GlobalTheory.WeilSmallAct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.FixLeftSchA
theorem _root_.solution (σ : E →ₐ[F] E) {n d : ℕ} (X : Spc F E n) (W : Spc F E d) (M : Model σ X W)
    (Mo : AddSubgroup (Fin n × Fin d → Af F)) (K : Set (Fin n × Fin d → Af F))
    (hMo : IsOpen (Mo : Set (Fin n × Fin d → Af F))) (hK : IsCompact K) :
    ∀ᶠ k in 𝓝 (1 : UA σ X.J), (mat k).map (Algebra.TensorProduct.map (fstA F) (AlgHom.id F E)) = 1 →
      ∀ w : (Fin n × Fin d → AF F) × (Fin n × Fin d → AF F), (fun i => (w.1 i).2) ∈ K → (fun i => (w.2 i).2) ∈ K →
        (∀ i, ((M.co.e (actAB (cA σ) (k, (1 : UA σ W.J)) (M.co.e.symm w)) - w).1 i).1 = 0 ∧
          ((M.co.e (actAB (cA σ) (k, (1 : UA σ W.J)) (M.co.e.symm w)) - w).2 i).1 = 0) ∧
        (fun i => ((M.co.e (actAB (cA σ) (k, (1 : UA σ W.J)) (M.co.e.symm w)) - w).1 i).2) ∈ Mo ∧
        (fun i => ((M.co.e (actAB (cA σ) (k, (1 : UA σ W.J)) (M.co.e.symm w)) - w).2 i).2) ∈ Mo := by
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) (AE F E)
  haveI : IsModuleTopology (AF F) (Matrix (Fin n) (Fin d) (AE F E)) :=
    inferInstanceAs (IsModuleTopology (AF F) (Fin n → Fin d → AE F E))
  set e := M.co.e with he
  let g : (Fin n × Fin d → Af F) × (Fin n × Fin d → Af F) → (Fin n × Fin d → AF F) × (Fin n × Fin d → AF F) :=
    fun y => (fun i => finA F (y.1 i), fun i => finA F (y.2 i))
  have hfin : Continuous (finA F) := continuous_const.prodMk continuous_id
  have hg : Continuous g :=
    (continuous_pi fun i => hfin.comp ((continuous_apply i).comp continuous_fst)).prodMk
      (continuous_pi fun i => hfin.comp ((continuous_apply i).comp continuous_snd))
  let Φ : UA σ X.J × ((Fin n × Fin d → AF F) × (Fin n × Fin d → AF F)) → (Fin n × Fin d → AF F) × (Fin n × Fin d → AF F) :=
    fun p => e ((mat p.1 - 1) * e.symm p.2)
  have hmat : Continuous (fun k : UA σ X.J => mat k) := Units.continuous_val.comp continuous_subtype_val
  have he1 : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have he2 : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hΦ : Continuous Φ :=
    he1.comp (((hmat.comp continuous_fst).sub continuous_const).matrix_mul (he2.comp continuous_snd))
  have hsnd : Continuous (fun a : AF F => a.2) := continuous_snd
  let f : (Fin n × Fin d → AF F) × (Fin n × Fin d → AF F) → (Fin n × Fin d → Af F) × (Fin n × Fin d → Af F) :=
    fun l => (fun i => (l.1 i).2, fun i => (l.2 i).2)
  have hf : Continuous f :=
    (continuous_pi fun i => hsnd.comp ((continuous_apply i).comp continuous_fst)).prodMk
      (continuous_pi fun i => hsnd.comp ((continuous_apply i).comp continuous_snd))
  let U := f ⁻¹' ((Mo : Set (Fin n × Fin d → Af F)) ×ˢ (Mo : Set (Fin n × Fin d → Af F)))
  have hU : IsOpen U := (hMo.prod hMo).preimage hf
  have hC : IsCompact (g '' (K ×ˢ K)) := (hK.prod hK).image hg
  have hev : ∀ᶠ k in 𝓝 (1 : UA σ X.J), ∀ v ∈ g '' (K ×ˢ K), Φ (k, v) ∈ U := by
    apply hC.eventually_forall_of_forall_eventually
    intro v _
    have h0 : Φ (1, v) ∈ U := by
      have : Φ (1, v) = 0 := by
        show e ((mat (1 : UA σ X.J) - 1) * e.symm v) = 0
        rw [show mat (1 : UA σ X.J) = 1 from rfl, sub_self, Matrix.zero_mul, map_zero]
      rw [this]
      exact ⟨Mo.zero_mem, Mo.zero_mem⟩
    exact hΦ.continuousAt (hU.mem_nhds h0)
  filter_upwards [hev] with k hk hmap w hw1 hw2
  have hinf := infOne_smul_sub_one (mat k) hmap
  rw [act_sub_left e k w]
  have hkill : ∀ x : Matrix (Fin n) (Fin d) (AE F E), infOne F • ((mat k - 1) * x) = 0 := fun x => by
    rw [← Matrix.smul_mul, hinf, Matrix.zero_mul]
  have hA : infOne F • e ((mat k - 1) * e.symm w) = 0 := by
    rw [← LinearEquiv.map_smul, hkill, map_zero]
  have hw : w = g (fun i => (w.1 i).2, fun i => (w.2 i).2) + infOne F • w :=
    Prod.ext (funext fun i => eq_fin_add_infOne_mul (w.1 i)) (funext fun i => eq_fin_add_infOne_mul (w.2 i))
  have hB : e ((mat k - 1) * e.symm w) = Φ (k, g (fun i => (w.1 i).2, fun i => (w.2 i).2)) := by
    show _ = e ((mat k - 1) * e.symm (g (fun i => (w.1 i).2, fun i => (w.2 i).2)))
    conv_lhs => rw [hw]
    rw [map_add, LinearEquiv.map_smul, Matrix.mul_add, Matrix.mul_smul, hkill, add_zero]
  have hmem := hk _ ⟨_, Set.mk_mem_prod hw1 hw2, rfl⟩
  rw [← hB] at hmem
  refine ⟨fun i => ⟨?_, ?_⟩, hmem.1, hmem.2⟩
  · exact fst_eq_zero_of_infOne_mul _ (congrArg (fun l => l.1 i) hA)
  · exact fst_eq_zero_of_infOne_mul _ (congrArg (fun l => l.2 i) hA)
end GlobalTheory.FixLeftSchA
