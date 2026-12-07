-- Prove2me | solution 1 for UpperTheory.Gal.Seam.bcCover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:51:42.850634+00:00
-- url     : https://prove2.me/submissions/3f5d3ba3-2f3e-487b-9edc-b644d44c7125

import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
import Definitions.hex_e6.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PFEtBasic
import Definitions.hex_7f.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PSplitsBasic
import Definitions.hex_65.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PSplitsPts
import Definitions.hex_d0.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PPtsOfSplits
import Definitions.hex_43.hex_35.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PIsoPts
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_2a.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_BcCover
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_03.hex_ce.Thm_Formalism_Per6_Loc2_hom_ext
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a5.hex_c1.Thm_GlobalTheory_WeylGL_flip
import Theorems.hex_c6.hex_7f.Thm_GroundTheory_Global_IdeleClassLimit_hom_ext
import Theorems.hex_5a.hex_d7.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat___185397b8dba4
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c1.hex_59.Thm_P2M_GroundTheory_Global_firstInequality__66e81aacc9f0
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_cb.hex_f6.Thm_P2M_UpperTheory_Reformulated_B_Qh34_aux1__94f92b22043b
import Theorems.hex_d9.hex_12.Thm_P2M_UpperTheory_Reformulated_B_Qh34_aux2__09dfafc3a222
import Theorems.hex_fd.hex_39.Thm_P2M_UpperTheory_Reformulated_B_Qh34_infiniteTrace_algebraMap__e3e49869e150
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_fe.hex_fd.Thm_P2M_UpperTheory_Reformulated_B_Qp7_summable_absNorm_rpow_inv__1131da3fa2ce
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_dc.hex_95.Thm_P2M_UpperTheory_Reformulated_B_RightCosetSpaceCompact_exists_isCompact_subset_mk_image__602cb71fd151
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_01.hex_fe.Thm_PositivityTheory_LocInh_IsFrac_hom_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
import Theorems.hex_70.hex_e6.Thm_UpperTheory_Gal_G3_pFEtBasic
import Theorems.hex_c3.hex_fe.Thm_UpperTheory_Gal_G3_pPtsOfSplits
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.GalV
open UpperTheory.Gal.Int.Geo UpperTheory.Gal.G3
namespace UpperTheory.Gal.Seam
private theorem fEt_bc : FEtBasic := pFEtBasic pPtsOfSplits
section
variable {k K O O' L : Type} [Field k] [Field K] [CommRing O] [CommRing O'] [Algebra O k] [Algebra O' K] [Field L]
  (τ : k →+* K) (φ : O →+* O')
variable {H : HTower k} {θ : H.Γ → L} (C : Cover H θ O) (hφ : ∀ x, algebraMap O' K (φ x) = τ (algebraMap O k x))
private theorem bcC_onto (h : C.Onto) : (bcC τ φ C hφ).Onto :=
  MorphismProperty.of_isPullback (P := @Surjective) (sqPi τ φ C hφ) h
private theorem bcC_lies (g : H.Γ) {T : Scheme.{0}} (s t : T ⟶ C.Y) (m : ℕ) (hL : C.Lies g s t m) {T' : Scheme.{0}}
    (v : T' ⟶ T) (s' t' : T' ⟶ pullback C.p (spf φ)) (hv : IsPullback v s' s (pullback.fst C.p (spf φ)))
    (ht : t' ≫ pullback.fst C.p (spf φ) = v ≫ t) (hp : t' ≫ pullback.snd C.p (spf φ) = s' ≫ pullback.snd C.p (spf φ)) :
    (bcC τ φ C hφ).Lies g s' t' m := by
  obtain ⟨hm, κ, h, h2, hF⟩ := hL
  have hsf : sB τ H g ≫ pullback.fst H.q (spf τ) = pullback.fst (H.s g ≫ H.q) (spf τ) ≫ H.s g := bcMap_fst _ _ _
  have htf : tB τ H g ≫ pullback.fst H.q (spf τ) = pullback.fst (H.s g ≫ H.q) (spf τ) ≫ H.t g := bcMap_fst _ _ _
  have hss : sB τ H g ≫ pullback.snd H.q (spf τ) = pullback.snd (H.s g ≫ H.q) (spf τ) := bcMap_snd _ _ _
  have hts : tB τ H g ≫ pullback.snd H.q (spf τ) = pullback.snd (H.s g ≫ H.q) (spf τ) := bcMap_snd _ _ _
  have l1 : (pullback.fst (H.s g ≫ H.q) (spf τ) ≫ κ) ≫ s = (sB τ H g ≫ piY τ φ C hφ) ≫ pullback.fst C.p (spf φ) := by
    rw [Category.assoc, Category.assoc, piY_fst, ← Category.assoc (sB τ H g), hsf, Category.assoc, h]
  have k1 : hv.lift _ _ l1 ≫ v = pullback.fst (H.s g ≫ H.q) (spf τ) ≫ κ := hv.lift_fst _ _ _
  have k2 : hv.lift _ _ l1 ≫ s' = sB τ H g ≫ piY τ φ C hφ := hv.lift_snd _ _ _
  generalize hv.lift _ _ l1 = κ' at k1 k2
  have e1 : κ' ≫ t' = tB τ H g ≫ piY τ φ C hφ := by
    apply pullback.hom_ext
    · rw [Category.assoc, ht, ← Category.assoc, k1, Category.assoc, Category.assoc, piY_fst, h2, ← Category.assoc (tB τ H g), htf,
        Category.assoc]
    · rw [Category.assoc, hp, ← Category.assoc, k2, Category.assoc, Category.assoc, piY_snd, ← Category.assoc, ← Category.assoc, hss, hts]

  let b : pullback (piY τ φ C hφ) s' ⟶ pullback C.π s :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst H.q (spf τ)) (pullback.snd _ _ ≫ v) (by
      rw [Category.assoc, ← piY_fst τ φ C hφ, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc, hv.w])
  have b1 : b ≫ pullback.fst C.π s = pullback.fst (piY τ φ C hφ) s' ≫ pullback.fst H.q (spf τ) := pullback.lift_fst _ _ _
  have b2 : b ≫ pullback.snd C.π s = pullback.snd (piY τ φ C hφ) s' ≫ v := pullback.lift_snd _ _ _
  have sA : IsPullback (pullback.fst (piY τ φ C hφ) s') (b ≫ pullback.snd C.π s) (pullback.fst H.q (spf τ) ≫ C.π) s := by
    rw [b2, ← piY_fst τ φ C hφ]
    exact (IsPullback.of_hasPullback (piY τ φ C hφ) s').paste_vert hv.flip
  have sB' : IsPullback (pullback.fst (piY τ φ C hφ) s') b (pullback.fst H.q (spf τ)) (pullback.fst C.π s) :=
    IsPullback.of_bot sA b1.symm (IsPullback.of_hasPullback C.π s)
  have sC : IsPullback b (pullback.fst (piY τ φ C hφ) s' ≫ pullback.snd H.q (spf τ)) (pullback.fst C.π s ≫ H.q) (spf τ) :=
    sB'.flip.paste_vert (IsPullback.of_hasPullback H.q (spf τ))
  have h' : sB τ H g ≫ piY τ φ C hφ = κ' ≫ s' := k2.symm
  have sq : IsPullback (pullback.fst (H.s g ≫ H.q) (spf τ)) (pullback.lift (sB τ H g) κ' h') (pullback.lift (H.s g) κ h) b := by
    refine sq_up (by rw [pullback.lift_fst_assoc]) (IsPullback.of_hasPullback _ _) sC ?_ ?_
    · apply pullback.hom_ext
      · rw [Category.assoc, b1, ← Category.assoc, pullback.lift_fst, hsf, Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, b2, ← Category.assoc, pullback.lift_snd, k1, Category.assoc, pullback.lift_snd]
    · rw [← Category.assoc, pullback.lift_fst, hss]
  exact ⟨hm, κ', h', e1, fEt_bc.1 _ _ _ _ m sq hF⟩
private theorem bcC_good (h : C.Good) : (bcC τ φ C hφ).Good := by
  intro g
  obtain ⟨T, s, t, d, m, hs, hst, hL⟩ := h g
  have hv := IsPullback.of_hasPullback s (pullback.fst C.p (spf φ))
  have c : (pullback.fst s (pullback.fst C.p (spf φ)) ≫ t) ≫ C.p =
      (pullback.snd s (pullback.fst C.p (spf φ)) ≫ pullback.snd C.p (spf φ)) ≫ spf φ := by
    rw [Category.assoc, hst, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc, pullback.condition]
  have sq := IsPullback.of_hasPullback C.p (spf φ)
  exact ⟨pullback s (pullback.fst C.p (spf φ)), pullback.snd _ _, sq.lift _ _ c, d, m, fEt_bc.1 _ _ _ _ d hv hs,
    sq.lift_snd _ _ _, bcC_lies τ φ C hφ g s t m hL _ _ _ hv (sq.lift_fst _ _ _) (sq.lift_snd _ _ _)⟩
end
end UpperTheory.Gal.Seam
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.GalV
open UpperTheory.Gal.Int.Geo UpperTheory.Gal.G3
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Seam
namespace UpperTheory.Gal.Seam
theorem _root_.solution : BcCover := by
  intro k K O O' L _ _ _ _ _ _ _ τ φ hφ H θ C
  refine ⟨bcC τ φ C hφ, pullback.fst C.p (spf φ), IsPullback.of_hasPullback C.p (spf φ), piY_fst τ φ C hφ,
    bcC_onto τ φ C hφ, bcC_good τ φ C hφ, ?_⟩
  intro g T s t m _ hL T' v s' t' hv ht hp
  exact bcC_lies τ φ C hφ g s t m hL v s' t' hv ht hp
end UpperTheory.Gal.Seam
