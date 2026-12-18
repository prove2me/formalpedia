-- Prove2me | solution 1 for GlobalTheory.USep.Setup.exists_poly_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:22:10.106133+00:00
-- url     : https://prove2.me/submissions/92b283a7-51e3-4c96-a32f-c7d3753f6d7a

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_05.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSysUOver
import Definitions.hex_3f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkLiftFiniteCoverNormalLocal
import Definitions.hex_86.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftFieldPointFiniteSurjectiveAfterExtensi
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_18.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftGenericFibre
import Theorems.hex_94.hex_4d.Thm_GlobalTheory_USep_Setup_exists_poly_points
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_3a.hex_bd.Thm_GlobalTheory_LaurentConst_hom_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_hom_ext
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep
noncomputable section
open GlobalTheory GlobalTheory.USep GlobalTheory.USep.Setup
namespace GlobalTheory.USep.Setup
theorem _root_.solution (V : Type) [CommRing V] [IsLocalRing V] [IsNoetherianRing V] (P : PolAV (Sp V)) (m : ℕ)
    (hm : 1 ≤ m) :
    ∃ F : Polynomial V, F.Monic ∧ ∀ (V₁ : Type) [CommRing V₁] [IsDomain V₁] (ρ : V →+* V₁) (G : Polynomial V),
      RootsIn ρ (F * G) → ∀ (A : Over (Sp V₁)) [GrpObj A] (φ : A.left ⟶ P.A.left), IsGrpPullback A P.A (spMap ρ) φ →
        ∃ (C : Type) (b : C → (𝟙_ (Over (Sp V₁)) ⟶ A)), Finite C ∧
          ∀ (K : Type) [Field K] (x : Sp K ⟶ Sp V₁) (p : Over.mk x ⟶ A), p ^ m = 1 → ∃ c, p = toUnit _ ≫ b c := by
  obtain ⟨h₁, h₂, -⟩ := GlobalTheory.abelianSchemeLaws_all.1.mulN _ P m hm
  let e : Sp V ⟶ P.A.left := (η[P.A]).left
  have he : e ≫ P.A.hom = 𝟙 _ := Over.w (η[P.A])
  have hfst : pullback.fst (mulA P.A m).left e ≫ P.A.hom = pullback.snd _ _ := by
    rw [← Over.w (mulA P.A m), ← Category.assoc, pullback.condition, Category.assoc, he, Category.comp_id]
  obtain ⟨F, hF, H⟩ := exists_poly_points V _ (pullback.snd (mulA P.A m).left e)
  refine ⟨F, hF, fun V₁ _ _ ρ G hR A _ φ hφ => ?_⟩
  obtain ⟨hfin, hex⟩ := H V₁ ρ G hR
  have w : ∀ s : {s : Sp V₁ ⟶ pullback (mulA P.A m).left e // s ≫ pullback.snd _ _ = spMap ρ},
      (s.1 ≫ pullback.fst _ _) ≫ P.A.hom = 𝟙 _ ≫ spMap ρ := fun s => by
    rw [Category.assoc, hfst, s.2, Category.id_comp]
  refine ⟨_, fun s => Over.homMk (hφ.1.lift _ _ (w s)) (hφ.1.lift_snd _ _ _), hfin, fun K _ x p hp => ?_⟩
  let t : (Over.mk x ⟶ A) →* (Over.mk (x ≫ spMap ρ) ⟶ P.A) :=
    MonoidHom.mk' (toBase hφ.1.w) fun a b => Over.OverMorphism.ext (hφ.2 _ a b _ _ rfl rfl).symm
  have h1 : t p ≫ mulA P.A m = toUnit _ ≫ η[P.A] := by
    rw [mulA, MonObj.comp_pow, Category.comp_id, ← map_pow, hp, map_one, Hom.one_def]
  have h2 : (p.left ≫ φ) ≫ (mulA P.A m).left = (x ≫ spMap ρ) ≫ e := congrArg (·.left) h1
  obtain ⟨s, hs, hx⟩ := hex K x (pullback.lift _ _ h2) (pullback.lift_snd _ _ _)
  refine ⟨⟨s, hs⟩, Over.OverMorphism.ext (hφ.1.hom_ext ?_ ?_)⟩
  · show p.left ≫ φ = (x ≫ hφ.1.lift _ _ (w ⟨s, hs⟩)) ≫ φ
    rw [Category.assoc, IsPullback.lift_fst, ← Category.assoc, hx, pullback.lift_fst]
  · rw [Over.w, Over.w]
end GlobalTheory.USep.Setup
