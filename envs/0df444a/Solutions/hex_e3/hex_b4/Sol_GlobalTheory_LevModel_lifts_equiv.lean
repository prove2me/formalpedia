-- Prove2me | solution 1 for GlobalTheory.LevModel.lifts_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:11.428248+00:00
-- url     : https://prove2.me/submissions/13e97e6f-91fe-4305-9133-550090e6011a

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_d5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverComponentOverBaseRationalIsometry
import Definitions.hex_e5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticGroupConjIsometryMovesCoverPoint
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackExistsUnique
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_a9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFramedLiftsEquivMovedGroupCosets
import Theorems.hex_d6.hex_84.Thm_GlobalTheory_LevModel_nonempty_equiv_sigma_quotient
import Theorems.hex_bb.hex_25.Thm_GlobalTheory_LevModel_exists_moved
import Theorems.hex_4f.hex_dc.Thm_GlobalTheory_LevModel_exists_moved_back
import Theorems.hex_f0.hex_26.Thm_GlobalTheory_LevModel_mem_dom_of_moved
import Theorems.hex_b6.hex_c2.Thm_GlobalTheory_LevModel_moved_iff
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_LevModel_eq_rmul_lact
import Theorems.hex_04.hex_f9.Thm_GlobalTheory_LevModel_eq_of_rmul_lact_eq
import Theorems.hex_11.hex_9e.Thm_GlobalTheory_LevModel_frOver_inj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_e6.hex_5c.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_35.hex_ca.Thm_GlobalTheory_CoverSec_frBor_down
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_2b.hex_ce.Thm_GlobalTheory_Dict_Extend_lact_one
import Theorems.hex_cf.hex_04.Thm_GlobalTheory_Dict_Extend_lact_rmul
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_1f.hex_a4.Thm_GlobalTheory_FrameLift_exists_frOver
import Theorems.hex_7f.hex_d6.Thm_GlobalTheory_FrameLift_frBor_lift
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_8c.hex_0f.Thm_GlobalTheory_ProperDiscontinuity_lact_one
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_14.hex_25.Thm_GlobalTheory_Reg_BorelGroupoid_frBor_groupoid
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_63.hex_00.Thm_GlobalTheory_ThetaBaseChange_exists_moved
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_2c.hex_d0.Thm_GlobalTheory_TorusQuotientLift_Graded_mem_map
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_af.hex_30.Thm_GlobalTheory_ZH_ClassWeight_exists_moved
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_4a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_invF_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_30.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_oneF_mem
import Theorems.hex_83.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_assoc
import Theorems.hex_d2.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_oneF
import Theorems.hex_8d.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_mul
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul
import Theorems.hex_d2.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_mem_dom_iff
import Theorems.hex_b2.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_one
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.LevModel
open CategoryTheory GlobalTheory.FrameLift ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.LevModel
theorem _root_.solution (d : DeltaDat Xo c 0) (σ₂ : d.c₂.F →+* ℂ) {r : ℕ}
    (B : Unf Xo c (σ₂.comp (d.eF : c.F →+* d.c₂.F)) r) (C : Unf d.Xo₂ d.c₂ σ₂ r) (hB : IsUnf B) (hC : IsUnf C)
    (π : C.Comp → B.Comp) (δ : C.Comp → GL (Fin r) E) (hGm : ∀ k₂, (C.X k₂).Gm = (B.X (π k₂)).Gm)
    (hiso : ∀ k₂ v w, herm (C.X k₂).Gm (((δ k₂) : Matrix (Fin r) (Fin r) E).mulVec v)
      (((δ k₂) : Matrix (Fin r) (Fin r) E).mulVec w) = herm (C.X k₂).Gm v w)
    (hle : ∀ k₂, (C.X k₂).Γ.map (MulAut.conj (δ k₂)).toMonoidHom ≤ (B.X (π k₂)).Γ)
    (hOv : ∀ k₂, Over d σ₂ B C k₂ (π k₂) (δ k₂)) (k : B.Comp) (x' : (B.X k).dom) :
    letI : Algebra c.F (CAt σ₂) := (σ₂.comp (d.eF : c.F →+* d.c₂.F)).toAlgebra
    Nonempty ({y₂ : FrPt d.Xo₂ d.c₂ (CAt σ₂) // FrOver d y₂ (B.un k x')} ≃
      Σ k₂ : {k₂ // π k₂ = k}, ↥(B.X k).Γ ⧸ (((C.X k₂.1).Γ.map (MulAut.conj (δ k₂.1)).toMonoidHom).subgroupOf (B.X k).Γ)) := by
  letI : Algebra c.F (CAt σ₂) := (σ₂.comp (d.eF : c.F →+* d.c₂.F)).toAlgebra
  have hG := GlobalTheory.abelianSchemeLaws_all.1.globalFns
  have G := GlobalTheory.Reg.BorelGroupoid.frBor_groupoid _ H Dw l Xo c (CAt σ₂)
  have G₂ := GlobalTheory.Reg.BorelGroupoid.frBor_groupoid _ H Dw d.l₂ d.Xo₂ d.c₂ (CAt σ₂)
  have hΨ : ∀ k₂ k, (C.X k₂).Ψ = (B.X k).Ψ := fun k₂ k => Finset.ext fun τ =>
    ((hC.2.1 k₂).2 τ).trans ((hB.2.1 k).2 τ).symm
  have hp : ∀ k₂ k, (C.X k₂).p0 = (B.X k).p0 := fun k₂ k => (hC.2.1 k₂).1.trans (hB.2.1 k).1.symm
  refine nonempty_equiv_sigma_quotient _ (fun y k₂ γ => ∃ (x₂ : (C.X k₂.1).dom) (t : Ix Dw → (CAt σ₂)ˣ)
      (x₁ : Frame (B.X k).Ψ r), ∃ b ∈ Bor (B.X k).Ψ r, FrBor t (C.un k₂.1 x₂) y.1 ∧
        Moved (C.X k₂.1) (B.X k) (δ k₂.1) x₂.1 x₁ ∧ x'.1 = rmul (lact γ.1 x₁) b) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨y₂, hy⟩
    obtain ⟨k₂, x₂, t, ht⟩ := hC.2.2.1 y₂
    obtain ⟨x₁, hm⟩ := exists_moved (hΨ k₂ (π k₂)) (δ k₂) x₂.1
    obtain ⟨hx₁, s, -, y₀, hb₀, ho⟩ := hOv k₂ x₂.1 x₂.2 x₁ hm
    have hb := GlobalTheory.CoverSec.frBor_down d hG ho hy ht
    have hc := G.2.1 _ _ _ _ _ hb₀ hb
    obtain ⟨γ, hγ, b, hb', e⟩ := (hB.2.2.2.1 (π k₂) k ⟨x₁, hx₁⟩ x').1 ⟨_, hc⟩
    obtain ⟨hk, e₂⟩ := Sigma.mk.inj_iff.1 e
    subst hk
    exact ⟨⟨k₂, rfl⟩, ⟨γ, hγ⟩, x₂, t, x₁, b, hb', ht, hm, eq_of_heq e₂⟩
  · rintro ⟨y₂, hy⟩ ⟨k₂, hk⟩ ⟨k₂', hk'⟩ γ γ' ⟨x₂, t, x₁, b, hb, ht, hm, e⟩ ⟨x₂', t', x₁', b', hb', ht', hm', e'⟩
    have hc := G₂.2.1 _ _ _ _ _ ht (G₂.2.2.1 _ _ _ ht')
    obtain ⟨g, hg, b₂, hb₂, e₂⟩ := (hC.2.2.2.1 k₂ k₂' x₂ x₂').1 ⟨_, hc⟩
    exact Subtype.ext (Sigma.mk.inj_iff.1 e₂).1.symm
  · rintro ⟨y₂, hy⟩ ⟨k₂, hk⟩ γ γ' ⟨x₂, t, x₁, b, hb, ht, hm, e⟩ ⟨x₂', t', x₁', b', hb', ht', hm', e'⟩
    subst hk
    have hc := G₂.2.1 _ _ _ _ _ ht (G₂.2.2.1 _ _ _ ht')
    obtain ⟨g, hg, b₂, hb₂, e₂⟩ := (hC.2.2.2.1 k₂ k₂ x₂ x₂').1 ⟨_, hc⟩
    have e₃ : x₂'.1 = rmul (lact g x₂.1) b₂ := eq_of_heq (Sigma.mk.inj_iff.1 e₂).2
    obtain ⟨b₃, hb₃, e₄⟩ := (moved_iff (hΨ k₂ (π k₂)) (δ k₂) g hm hm').1 ⟨b₂, hb₂, e₃⟩
    have hh : MulAut.conj (δ k₂) g ∈ (B.X (π k₂)).Γ := hle k₂ (Subgroup.mem_map.2 ⟨g, hg, rfl⟩)
    obtain ⟨hx₁, -⟩ := hOv k₂ x₂.1 x₂.2 x₁ hm
    have e₅ : rmul (lact γ.1 x₁) b = rmul (lact (γ'.1 * MulAut.conj (δ k₂) g) x₁) (rmul b₃ b') := by
      rw [← e, e', e₄, lact_rmul, lact_mul, ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.rmul_assoc]
    have e₆ := eq_of_rmul_lact_eq (B.X (π k₂)) γ.2 (Subgroup.mul_mem _ γ'.2 hh) hx₁ hb
      (ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.mul_mem _ hb₃ hb') e₅
    rw [Subgroup.mem_subgroupOf]
    have e₇ : ((γ⁻¹ * γ' : (B.X (π k₂)).Γ) : GL (Fin r) E) = (MulAut.conj (δ k₂) g)⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, e₆]
      group
    rw [e₇]
    exact Subgroup.inv_mem _ (Subgroup.mem_map.2 ⟨g, hg, rfl⟩)
  · rintro ⟨y₂, hy⟩ ⟨y₂', hy'⟩ ⟨k₂, hk⟩ γ γ' ⟨x₂, t, x₁, b, hb, ht, hm, e⟩ ⟨x₂', t', x₁', b', hb', ht', hm', e'⟩ hγ
    subst hk
    rw [Subgroup.mem_subgroupOf] at hγ
    obtain ⟨g, hg, hgγ⟩ := Subgroup.mem_map.1 hγ
    have hc : (γ.1)⁻¹ * γ'.1 = MulAut.conj (δ k₂) g := by
      rw [← Subgroup.coe_inv, ← Subgroup.coe_mul]
      exact hgγ.symm
    have e₁ := eq_rmul_lact (B.X (π k₂)) hb (e.symm.trans e')
    rw [hc] at e₁
    obtain ⟨b₂, hb₂, e₂⟩ := (moved_iff (hΨ k₂ (π k₂)) (δ k₂) g hm' hm).2
      ⟨_, ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.mul_mem _ hb' (ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.invF_mem _ hb), e₁⟩
    obtain ⟨s, hs⟩ := (hC.2.2.2.1 k₂ k₂ x₂' x₂).2 ⟨g, hg, b₂, hb₂, by rw [e₂]⟩
    exact Subtype.ext (frOver_inj d hG hy hy' (ht.1.trans (hs.1.trans ht'.1.symm)))
  · rintro ⟨k₂, rfl⟩ ⟨γ, hγ⟩
    have hx₁ : lact γ⁻¹ x'.1 ∈ (B.X (π k₂)).dom :=
      (ReciprocityTheory.ChartRestriction.G.AR.Up.PairUnfoldPf.lact_mem_dom_iff _ (Subgroup.inv_mem _ hγ) _).2 x'.2
    obtain ⟨x₂, hm⟩ := exists_moved_back (hΨ k₂ (π k₂)) (δ k₂) (lact γ⁻¹ x'.1)
    have hx₂ : x₂ ∈ (C.X k₂).dom := mem_dom_of_moved (δ k₂) (hp k₂ _) (hΨ k₂ _) (hGm k₂) (hiso k₂) hm hx₁
    obtain ⟨hx₁', s, -, y₀, hb₀, ho⟩ := hOv k₂ x₂ hx₂ _ hm
    have ex : x'.1 = rmul (lact γ (lact γ⁻¹ x'.1)) (ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.oneF _) := by
      rw [ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.rmul_oneF, ← lact_mul, mul_inv_cancel, lact_one]
    obtain ⟨t₁, ht₁⟩ := (hB.2.2.2.1 _ _ ⟨_, hx₁'⟩ x').2
      ⟨γ, hγ, ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.oneF _, ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.oneF_mem _, by rw [← ex]⟩
    have hw := G.2.1 _ _ _ _ _ (G.2.2.1 _ _ _ hb₀) ht₁
    have e : ((C.un k₂ ⟨x₂, hx₂⟩).x ≫ d.r) = (B.un (π k₂) x').x := ho.1.trans hw.1.symm
    obtain ⟨y₂, hy₂x, hy₂⟩ := exists_frOver (S := CAt σ₂) d (fun _ => rfl) (B.un (π k₂) x') _ e (C.un k₂ ⟨x₂, hx₂⟩).x_over
    exact ⟨⟨y₂, hy₂⟩, ⟨x₂, hx₂⟩, _, _, ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.oneF _, ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf.oneF_mem _,
      frBor_lift d hG ho hy₂ hy₂x hw, hm, ex⟩
end GlobalTheory.LevModel
