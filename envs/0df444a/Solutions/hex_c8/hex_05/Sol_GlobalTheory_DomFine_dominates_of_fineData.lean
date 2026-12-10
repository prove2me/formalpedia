-- Prove2me | solution 1 for GlobalTheory.DomFine.dominates_of_fineData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:14:09.065364+00:00
-- url     : https://prove2.me/submissions/0dfcaf2d-6f1f-495b-962f-feda736328d7

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_1e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericEmbeddingLocalizedModelStatement
import Definitions.hex_95.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmplePointsLocalizedModelStatement
import Definitions.hex_b0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalSectionFlatPreimmersionStatement
import Definitions.hex_40.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSectionsFlatMonomorphismStatement
import Definitions.hex_79.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MorphismToLocalizedModelStatement
import Definitions.hex_c9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleOnLocalizedModel
import Theorems.hex_ac.hex_ba.Thm_GlobalTheory_DomFine_model_basics
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_a7.hex_3b.Thm_GlobalTheory_T_ample_points_localized_model
import Theorems.hex_82.hex_7d.Thm_GlobalTheory_T_exists_extension_of_local_maps_agree_at_generic_points
import Theorems.hex_af.hex_3e.Thm_GlobalTheory_T_exists_local_section_flat_preimmersion
import Theorems.hex_78.hex_ed.Thm_GlobalTheory_T_generic_embedding_localized_model
import Theorems.hex_fc.hex_3e.Thm_GlobalTheory_T_morphism_to_localized_model
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Models GlobalTheory.TorRef
open GlobalTheory GlobalTheory.DomFine
namespace GlobalTheory.DomFine
theorem _root_.solution : FreeSt → ExtendSt → ExtAtSt → GlueSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Z : Model Xo c (algebraMap (𝓞 c.F) c.F)) (R : Type) [CommRing R] (a : 𝓞 c.F) (b : 𝓞 c.F →+* R) (ω : R →+* c.F) (C : Model Xo c ω) (m : ℕ), IsDedFrac ω → ω.comp b = algebraMap (𝓞 c.F) c.F → @IsLocalization.Away (𝓞 c.F) _ a R _ b.toAlgebra → 1 ≤ m → AmpAt C m → (∀ z : Z.X, ∃ (R' : Type) (_ : CommRing R') (_ : IsDomain R') (_ : IsLocalRing R') (ξ : Sp R' ⟶ Z.X) (t : SAB H (Sp R')) (_ : SABMap t Z.t ξ) (P : PELUnif (maximalIdeal R') t), IsCN R' ∧ ξ (closedPoint R') = z ∧ (Scheme.stalkClosedPointTo ξ).hom.Flat ∧ FineData P.D.toPre 1 ∧ FineData P.D.toPre (m ^ 2)) → Dominates Z C b := by
  intro hFr hEx hAt _ E _ _ _ H D l Xo c Z R _ a b ω C m hω hb hloc hm hAmp hpts
  have hZs : Z.j ≫ Z.s = pullback.snd _ _ ≫ spMap ω ≫ spMap b := by
    rw [Model.j, Category.assoc, pullback.condition, ← Category.assoc, Z.jQ_over, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hb]
  let jX : Xo.XF c ⟶ pullback Z.s (spMap b) :=
    pullback.lift Z.j (pullback.snd _ _ ≫ spMap ω) (by rw [hZs, Category.assoc])
  have hjX : jX ≫ pullback.fst _ _ = Z.j := pullback.lift_fst _ _ _
  obtain ⟨hfo, hXn, hXnorm, hXZ, hpre, hfl, hdom, hqc, hjs, huniq⟩ :=
    GlobalTheory.T.generic_embedding_localized_model E H D l Xo c Z R a b ω C hω hb hloc jX hjX
  obtain ⟨hCj, hred, hUn, hCft, hCsep, hRsep⟩ := GlobalTheory.DomFine.model_basics E H D l Xo c Z R a b ω C hω hb hloc
  have hgs : C.j ≫ C.s = jX ≫ pullback.snd _ _ := by rw [hCj, hjs]
  have key : ∀ x : ↥(pullback Z.s (spMap b)), ∃ (V : (pullback Z.s (spMap b)).Opens) (hx : x ∈ V)
      (h : V.toScheme ⟶ C.X) (p : ↥(pullback Z.s (spMap b))) (hp : p ∈ V)
      (v : Spec ((pullback Z.s (spMap b)).presheaf.stalk p) ⟶ Xo.XF c), p ⤳ x ∧ (∀ q, q ⤳ p → q = p) ∧
        v ≫ jX = (pullback Z.s (spMap b)).fromSpecStalk p ∧ V.fromSpecStalkOfMem p hp ≫ h = v ≫ C.j := by
    intro x
    obtain ⟨R', _, _, _, ξ, y, χ, hξx, hξfl, hy, hχ, hχs, hgen⟩ :=
      GlobalTheory.T.ample_points_localized_model hFr hEx E H D l Xo c Z R a b ω C hω hb hloc m hm hAmp hpts jX hjX x
    let w₀ : Sp (FractionRing R') := closedPoint (FractionRing R')
    have hpr : (jK R' ≫ ξ) w₀ ∈ Set.range jX := ⟨y w₀, by rw [← Scheme.Hom.comp_apply, hy]⟩
    obtain ⟨W, f, v, hpW, hv, hfs, hfc⟩ := GlobalTheory.T.exists_local_section_flat_preimmersion (Sp R) _ (Xo.XF c) C.X (pullback.snd _ _) C.s jX C.j hCft hCsep hXn
      hXnorm hred hpre hfl hgs _ hpr (hgen w₀)
    have hrange : Set.range (jK R' ≫ ξ) ⊆ Set.range W.ι := by
      rintro _ ⟨w, rfl⟩
      rw [Subsingleton.elim w w₀, Scheme.Opens.range_ι]
      exact hpW
    let yW := IsOpenImmersion.lift W.ι (jK R' ≫ ξ) hrange
    have hyW : yW ≫ W.ι = jK R' ≫ ξ := IsOpenImmersion.lift_fac _ _ _
    have hext := hAt _ _ W.toScheme C.X (Sp R) (𝟙 _) W.ι f (pullback.snd _ _) C.s R' ξ yW χ inferInstance hCsep hCft
      hfs hξfl (by rw [hyW, Category.comp_id]) (by rw [hχ]; exact (hfc _ yW y (by rw [hyW, hy])).symm)
      (by rw [hχs, Category.id_comp])
    rw [hξx] at hext
    obtain ⟨V, h, hxV, hV⟩ := hext
    have hpx : (jK R' ≫ ξ) w₀ ⤳ x := by
      rw [← hξx, Scheme.Hom.comp_apply]
      exact (IsLocalRing.specializes_closedPoint _).map ξ.continuous
    have hpV : (jK R' ≫ ξ) w₀ ∈ V := hpx.mem_open V.2 hxV
    refine ⟨V, hxV, h, _, hpV, v, hpx, hgen w₀, hv, ?_⟩
    rw [hV _ (V.fromSpecStalkOfMem _ hpV) (W.fromSpecStalkOfMem _ hpW)
      (by rw [Category.comp_id, Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.Opens.fromSpecStalkOfMem_ι])]
    exact hfc _ _ v (by rw [Scheme.Opens.fromSpecStalkOfMem_ι, hv])
  obtain ⟨F, hFs, hFj⟩ := GlobalTheory.T.exists_extension_of_local_maps_agree_at_generic_points (Sp R) _ (Xo.XF c) C.X (pullback.snd _ _) C.s jX C.j hCft hCsep hRsep hXn hXnorm hred
    hUn inferInstance hfl hgs key
  exact GlobalTheory.T.morphism_to_localized_model E H D l Xo c Z R a b ω C hω hb hloc F hFs (fun u hu => by rw [huniq u hu, hFj])
end GlobalTheory.DomFine
