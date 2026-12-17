-- Prove2me | solution 1 for GlobalTheory.BadPt.FrobSpan.lattice_inf_span_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:40:39.737847+00:00
-- url     : https://prove2.me/submissions/b500b3bb-0cb9-482e-8db2-be6363ccc471

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_ed.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZero
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_8f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerschiebungFrobeniusKernelRangeStatement
import Definitions.hex_32.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaInjectiveSaturationStatement
import Definitions.hex_4d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorExtensionSurjectiveFieldStatement
import Definitions.hex_0b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleWeilPairingIntegralExtension
import Theorems.hex_aa.hex_f6.Thm_GlobalTheory_BadPt_FrobSpan_exists_smul_eq
import Theorems.hex_60.hex_fd.Thm_GlobalTheory_BadPt_FrobSpan_injective_of_free
import Theorems.hex_f0.hex_c4.Thm_GlobalTheory_BadPt_FrobSpan_vecExtMap_comp
import Theorems.hex_f2.hex_32.Thm_GlobalTheory_BadPt_FrobSpan_vecExtMap_iso
import Theorems.hex_60.hex_6e.Thm_GlobalTheory_BadPt_FrobSpan_omegaMap_iso
import Theorems.hex_5d.hex_44.Thm_GlobalTheory_BadPt_FrobSpan_toBase_omegaMap
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_BadPt_FrobSpan_toBase_vecExtMap
import Theorems.hex_6c.hex_39.Thm_GlobalTheory_BadPt_FrobSpan_vecExtMap_dualHom_bijective
import Theorems.hex_30.hex_bc.Thm_GlobalTheory_BadPt_FrobSpan_omegaMap_injective_of_antisymm
import Theorems.hex_b5.hex_02.Thm_GlobalTheory_BadPt_FrobSpan_inf_span_eq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_e1.hex_37.Thm_GlobalTheory_CurveRootGeometry_IsActPull_comp
import Theorems.hex_2c.hex_31.Thm_GlobalTheory_DeRham_IsKSValue_baseChange
import Theorems.hex_f9.hex_96.Thm_GlobalTheory_DeRham_IsLieImage_baseChange
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_da.hex_aa.Thm_GlobalTheory_FlagLocal_Same_comp
import Theorems.hex_4d.hex_b7.Thm_GlobalTheory_FlagTan_IsDef_baseChange
import Theorems.hex_55.hex_08.Thm_GlobalTheory_FlagTan_IsJacOrd_baseChange
import Theorems.hex_bd.hex_4b.Thm_GlobalTheory_FlagTan_IsJacVal_baseChange
import Theorems.hex_88.hex_09.Thm_GlobalTheory_FlagTan_IsKS_baseChange
import Theorems.hex_6a.hex_0f.Thm_GlobalTheory_FlagTan_IsShift_baseChange
import Theorems.hex_56.hex_dd.Thm_GlobalTheory_FlagTan_IsTanFrame_baseChange
import Theorems.hex_28.hex_13.Thm_GlobalTheory_FlagTan_IsVert_baseChange
import Theorems.hex_83.hex_73.Thm_GlobalTheory_FlagTan_IsWedgeOrd_baseChange
import Theorems.hex_18.hex_95.Thm_GlobalTheory_FlagTan_IsWedgeVal_baseChange
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_90.hex_3e.Thm_GlobalTheory_FrameFibre_exists_smul_eq
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_HilbertSamuel_Data_IntegralBound_baseChange
import Theorems.hex_7f.hex_bd.Thm_GlobalTheory_HilbertSamuel_Geo_Positivity_baseChange
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_24.hex_a7.Thm_GlobalTheory_Idele_exists_smul_eq
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_a8.hex_47.Thm_GlobalTheory_OddLinearisation_comp_neg
import Theorems.hex_65.hex_75.Thm_GlobalTheory_PDivGroup_liftSemi_vecExt_bijective
import Theorems.hex_c2.hex_01.Thm_GlobalTheory_PDivGroup_omega_baseChange_bijective
import Theorems.hex_bc.hex_5b.Thm_GlobalTheory_PPAS_IsHodge_flat
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_aa.hex_0a.Thm_GlobalTheory_Published_BismutKoehlerTorsionWith_flat
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_9f.hex_9c.Thm_GlobalTheory_Raynaud_IsExtension_baseChange
import Theorems.hex_99.hex_68.Thm_GlobalTheory_Raynaud_IsFormalIso_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_61.hex_a3.Thm_GlobalTheory_T_dieudonne_modules_free_finite
import Theorems.hex_64.hex_f0.Thm_GlobalTheory_T_omega_injective_saturation
import Theorems.hex_aa.hex_e9.Thm_GlobalTheory_T_vector_extension_surjective_field
import Theorems.hex_ff.hex_c1.Thm_GlobalTheory_T_verschiebung_frobenius_kernel_range
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_1b.hex_23.Thm_GlobalTheory_UnifObj_exists_smul_eq
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_60.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_exists_smul_eq
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.BadPt GlobalTheory.BadPt.FrobSpan
namespace GlobalTheory.BadPt.FrobSpan
theorem _root_.solution (hW : GlobalTheory.Published.BarsottiTateDieudonne.WittModule) (p : ℕ) [Fact p.Prime]
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type) [Field K] [Algebra R K]
    [IsFractionRing R K] (hR : (p : R) = 0) (hK : (p : K) = 0) (Γ : PDivGroup p R) (𝒜 : PDivGroup p K)
    (κ : Γ.baseChange K ⟶ 𝒜) (w : 𝒜 ⟶ 𝒜.dual) [Module R 𝒜.RigExt] [IsScalarTower R K 𝒜.RigExt]
    (hκ : Function.Bijective (omegaMap _ _ κ)) (hw : Function.Bijective (vecExtMap w)) (h : Γ ⟶ Γ.dual)
    (hh : PDivGroup.baseChangeMap K h = κ ≫ weilProj κ w) (hκ₁ : Function.Surjective (κ.app 1))
    (ha : 𝒜.bidual.hom ≫ dualHom _ _ w = -w) :
    lattice κ w ⊓ (Submodule.span K (Set.range (absFrob hK 𝒜).rig)).restrictScalars R =
      Submodule.span R ((absFrob hK 𝒜).rig '' (lattice κ w : Set 𝒜.RigExt)) := by
  obtain ⟨f₁, -, f₂, -, f₃, -⟩ := T.dieudonne_modules_free_finite hW p R hR Γ
  obtain ⟨-, -, -, -, f₄, -⟩ := T.dieudonne_modules_free_finite hW p R hR Γ.dual
  obtain ⟨-, -, -, -, -, -, f₅, -⟩ := T.dieudonne_modules_free_finite hW p R hR (frobTwist hR Γ.dual)
  obtain ⟨-, -, c₁, c₂⟩ := T.verschiebung_frobenius_kernel_range hW p R hR Γ.dual
  haveI := IsLocalization.flat K (nonZeroDivisors R)
  have k₁ := T.vector_extension_surjective_field hW p K hK _ _ κ hκ₁ hκ
  have k₂ : Function.Bijective (vecExtMap (w ≫ dualHom _ _ κ)) := by
    rw [show ⇑(vecExtMap (w ≫ dualHom _ _ κ)) = _ ∘ _ from funext (vecExtMap_comp _ _)]
    exact hw.comp (vecExtMap_dualHom_bijective hK κ hκ)
  have hπ : Function.Bijective (vecExtMap (weilProj κ w)) := by
    rw [weilProj, ← Category.assoc, show ⇑(vecExtMap ((w ≫ dualHom _ _ κ) ≫ _)) = _ ∘ _ from
      funext (vecExtMap_comp _ _)]
    exact k₂.comp (vecExtMap_iso _)
  have k₃ : Function.Injective (omegaMap _ _ (κ ≫ w ≫ dualHom _ _ κ)) := by
    refine omegaMap_injective_of_antisymm hK _ ?_ ?_
    · rw [show ⇑(vecExtMap (κ ≫ w ≫ dualHom _ _ κ)) = _ ∘ _ from funext (vecExtMap_comp _ _)]
      exact k₁.comp k₂.2
    · rw [dualHom_comp, dualHom_comp, Category.assoc, ← Category.assoc, bidual_hom_dualHom_dualHom,
        Category.assoc, ← Category.assoc _ (dualHom _ _ w), ha, Preadditive.neg_comp, Preadditive.comp_neg]
  have k₄ : Function.Injective (omegaMap _ _ (PDivGroup.baseChangeMap K h)) := by
    rw [hh, weilProj, ← Category.assoc w, ← Category.assoc, omegaMap_comp, LinearMap.coe_comp]
    exact k₃.comp (omegaMap_iso _).1
  have hi : Function.Injective (omegaMap _ _ h) := fun x y e =>
    injective_of_free _ (Γ.dual.omega_baseChange_bijective K hR).1
      (k₄ (by rw [← toBase_omegaMap, ← toBase_omegaMap, e]))
  have hs := (T.omega_injective_saturation hW p R hR _ _ h hi fun x => by
    obtain ⟨u₀, hu₀⟩ := k₁ ((Γ.toBase K).vecExt x)
    obtain ⟨u, rfl⟩ := hπ.2 u₀
    obtain ⟨r, hr, v, hv⟩ := exists_smul_eq _ (Γ.dual.liftSemi_vecExt_bijective K hR (.inl inferInstance)).2 u
    refine ⟨r, hr, v, injective_of_free _ (Γ.liftSemi_vecExt_bijective K hR (.inl inferInstance)).1 ?_⟩
    rw [toBase_vecExtMap, hh, hv, map_smul, vecExtMap_comp, hu₀, map_smulₛₗ]).1
  refine inf_span_eq hR hK κ _ h hh hκ.1 hπ hi hs fun r y hr hy => ?_
  rw [← c₂, ← c₁, LinearMap.mem_ker] at hy ⊢
  rw [map_smul] at hy
  exact (smul_eq_zero.1 hy).resolve_left hr
end GlobalTheory.BadPt.FrobSpan
