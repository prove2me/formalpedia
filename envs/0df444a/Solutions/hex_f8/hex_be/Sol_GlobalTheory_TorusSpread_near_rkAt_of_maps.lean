-- Prove2me | solution 1 for GlobalTheory.TorusSpread.near_rkAt_of_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:19:40.598731+00:00
-- url     : https://prove2.me/submissions/d1449194-4165-4902-bea2-15f250a24c1c

import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProjectiveOverRingByChartsAbelianVariety
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_4f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MorphismDescendsToSubring
import Definitions.hex_45.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteTypeSubringAdjoin
import Definitions.hex_b5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsProjOverDescendsToSubring
import Definitions.hex_db.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeometricallyConnectedOpenConditionSmoothProject
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGrpSchemeDescendsToFgSubring
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_41.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupSchemeMorphismDescends
import Definitions.hex_be.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusExtensionDescends
import Definitions.hex_e2.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SchemeDescendsToSubalgebra
import Definitions.hex_04.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsSemiAbelianOfProperGenericTorusExtensionSpecialFiber
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FlatAndSurjectiveOfSurjectivePoints
import Definitions.hex_7d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionSpreadsOut
import Theorems.hex_7c.hex_d3.Thm_GlobalTheory_TorusSpread_Near_mono
import Theorems.hex_44.hex_3c.Thm_GlobalTheory_TorusSpread_Near_and
import Theorems.hex_61.hex_bc.Thm_GlobalTheory_TorusSpread_near_surjective
import Theorems.hex_2d.hex_4a.Thm_GlobalTheory_TorusSpread_near_isPullback
import Theorems.hex_ab.hex_b0.Thm_GlobalTheory_TorusSpread_rkAt_of_fibre
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_08.hex_6d.Thm_GlobalTheory_BdFib_AbLe_mono
import Theorems.hex_ba.hex_1a.Thm_GlobalTheory_BdFib_Large_and
import Theorems.hex_1c.hex_f1.Thm_GlobalTheory_ClsVal_Cmp_ReadsAlg_mono
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_ClsVal_Cmp_ValuesAlg_mono
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_4f.hex_46.Thm_GlobalTheory_CoordAdd_toUnit_left
import Theorems.hex_41.hex_99.Thm_GlobalTheory_CovTop_Deep_Good_mono
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_Ex_Mono_mono
import Theorems.hex_ea.hex_00.Thm_GlobalTheory_ExtUnique_isMonHom_of_isGrpPullback
import Theorems.hex_ff.hex_68.Thm_GlobalTheory_ExtUnique_isSchemeTheoreticallyDominant_spec_of_injective
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ExtUnique_over_hom_ext_of_isPullback
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_d0.hex_71.Thm_GlobalTheory_FlagBundle_Par_mono
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_0f.hex_4a.Thm_GlobalTheory_HomDescent_isGrpPullback_bcMap
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_5d.hex_3d.Thm_GlobalTheory_IsSmoothBlowupSeq_mono
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_88.hex_09.Thm_GlobalTheory_LevCover_ClopenCond_and
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_LocLift_HasForm_of_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_7f.hex_c0.Thm_GlobalTheory_Mean4O_ObjOf_mono
import Theorems.hex_00.hex_ed.Thm_GlobalTheory_Mem_Base_RootsIn_mono
import Theorems.hex_92.hex_c7.Thm_GlobalTheory_PolFan_IsPolFan_mono
import Theorems.hex_bd.hex_80.Thm_GlobalTheory_PolFan_NoSelfInt_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_bd.hex_de.Thm_GlobalTheory_SplitTorus_isGrpPullback_bcMap
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_38.hex_67.Thm_GlobalTheory_TangentCrit_locallyOfFinitePresentation_of_comp
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_dc.hex_47.Thm_GlobalTheory_UU_eSec_comp_of_isGrpPullback
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_87.hex_74.Thm_GlobalTheory_Vanishing_VanishesTo_mono
import Theorems.hex_93.hex_3d.Thm_GlobalTheory_ZH_LabelKernel_toUnit_left
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_c7.hex_9b.Thm_GlobalTheory_ZJ_eSec_comp_of_isGrpPullback
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left
import Theorems.hex_78.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_mono
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusSpread
namespace GlobalTheory.TorusSpread
theorem _root_.solution {k : Type} [Field k] (A : Subring k) {X : Type} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {G B : Over (Sp A)} [GrpObj G] [GrpObj B] [Smooth G.hom] [IsSeparated G.hom]
    [QuasiCompact G.hom] [GeometricallyConnected G.hom] [Smooth B.hom] [IsSeparated B.hom] [QuasiCompact B.hom]
    {G' B' : Over (Sp k)} [GrpObj G'] [GrpObj B'] {φ : G'.left ⟶ G.left} {β : B'.left ⟶ B.left}
    (hG : IsGrpPullback G' G (spMap A.subtype) φ) (hB : IsGrpPullback B' B (spMap A.subtype) β)
    (q' : G' ⟶ B') [IsMonHom q'] [Surjective q'.left] (i' : splitTorus (Sp k) X ⟶ G') [IsMonHom i']
    (hk : IsPullback i' (toUnit _) q' η[B']) (q : G ⟶ B) (hq : φ ≫ q.left = q'.left ≫ β)
    (i : splitTorus (Sp A) X ⟶ G) (hi : SplitTorus.bcMap (spMap A.subtype) X ≫ i.left = i'.left ≫ φ)
    (hab : Near (spMap A.subtype) (AbAt B)) : Near (spMap A.subtype) (RkAt G (Module.finrank ℤ X)) := by
  have := ExtUnique.isSchemeTheoreticallyDominant_spec_of_injective (CommRingCat.ofHom A.subtype) A.subtype_injective
  have hT := SplitTorus.isGrpPullback_bcMap (spMap A.subtype) X
  have := ExtUnique.isMonHom_of_isGrpPullback hG hB q' q hq.symm
  have := ExtUnique.isMonHom_of_isGrpPullback hT hG i' i hi.symm
  have k₀ : IsPullback i'.left (splitTorus (Sp k) X).hom q'.left (η[B']).left := by
    have := hk.map (Over.forget _)
    rw [← Rosenlicht.toUnit_left]
    exact this
  have sq : IsPullback φ q'.left q.left β := by
    refine IsPullback.of_bot ?_ hq hB.1
    rw [Over.w, Over.w]; exact hG.1
  have k₁ := k₀.paste_horiz sq
  rw [← hi, GlobalTheory.UU.eSec_comp_of_isGrpPullback hB] at k₁
  have w : i.left ≫ q.left = (splitTorus (Sp A) X).hom ≫ (η[B]).left := by
    have : i ≫ q = toUnit _ ≫ η[B] := ExtUnique.over_hom_ext_of_isPullback hT.1 (by
      rw [Over.comp_left, Over.comp_left, ← Category.assoc, k₁.w, Rosenlicht.toUnit_left, ← Category.assoc,
        ← Category.assoc, hT.1.w])
    rw [← Rosenlicht.toUnit_left]
    exact congrArg (fun z => z.left) this
  have : LocallyOfFinitePresentation (q.left ≫ B.hom) := by rw [Over.w]; infer_instance
  have : QuasiCompact (q.left ≫ B.hom) := by rw [Over.w]; infer_instance
  have : IsSeparated (q.left ≫ B.hom) := by rw [Over.w]; infer_instance
  have : LocallyOfFinitePresentation q.left := TangentCrit.locallyOfFinitePresentation_of_comp _ B.hom
  have : QuasiCompact q.left := .of_comp _ B.hom
  have : IsSeparated q.left := .of_comp _ B.hom
  let e : Sp A ⟶ B.left := (η[B]).left
  let c : (splitTorus (Sp A) X).left ⟶ pullback q.left e := pullback.lift _ _ w
  have c₁ : c ≫ pullback.fst _ _ = i.left := pullback.lift_fst _ _ _
  have c₂ : c ≫ pullback.snd _ _ = (splitTorus (Sp A) X).hom := pullback.lift_snd _ _ _
  have : Smooth (c ≫ pullback.snd _ _) := by rw [c₂]; infer_instance
  have : IsAffineHom (c ≫ pullback.snd _ _) := by rw [c₂]; infer_instance
  have hiso := near_isPullback A c (pullback.snd _ _) (τ := SplitTorus.bcMap (spMap A.subtype) X)
    (t := (splitTorus (Sp k) X).hom) (by rw [c₂]; exact hT.1)
    (IsPullback.of_right (by rw [Category.assoc, c₁]; exact k₁) (by rw [Category.assoc, c₂, hT.1.w])
      (IsPullback.of_hasPullback q.left e))
  refine ((hab.and (near_surjective A q.left B.hom hB.1 hq)).and hiso).mono fun K _ y ⟨⟨h₁, h₂⟩, h₃⟩ => ?_
  refine rkAt_of_fibre h₁ q h₂ i ?_
  have := (h₃ _ _ _ (by rw [c₂]; exact SplitTorus.isPullback_bcMap y X)).paste_horiz
    (IsPullback.of_hasPullback q.left e)
  rwa [Category.assoc, c₁] at this
end GlobalTheory.TorusSpread
