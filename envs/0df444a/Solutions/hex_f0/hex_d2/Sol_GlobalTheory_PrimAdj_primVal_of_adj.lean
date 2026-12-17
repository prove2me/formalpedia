-- Prove2me | solution 1 for GlobalTheory.PrimAdj.primVal_of_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:17:05.30755+00:00
-- url     : https://prove2.me/submissions/39815854-f911-4f52-93d8-dd108c9a57c3

import Mathlib
import Definitions.hex_ab.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveValueOfRingElementPsiRelation
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_58.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiEqTauOfBundlePrimitiveForEndomorphism
import Definitions.hex_cb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTripleLinearTorsionIso
import Definitions.hex_d8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRingActionDegenerationLinearUniformisation
import Definitions.hex_b5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupHomInducedMapsUnique
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMultiplierEqOfPrimitiveAdjointBundle
import Theorems.hex_cb.hex_e9.Thm_GlobalTheory_PrimAdj_xO_add_star
import Theorems.hex_69.hex_03.Thm_GlobalTheory_PrimAdj_polyAct_X
import Theorems.hex_07.hex_00.Thm_GlobalTheory_PrimAdj_polyAct_star
import Theorems.hex_60.hex_33.Thm_GlobalTheory_PrimAdj_adjCls_all
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_18.hex_c0.Thm_GlobalTheory_ActDescent_exists_oAct
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_85.hex_00.Thm_GlobalTheory_ArcPull_exists_oAct
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_dc.hex_4b.Thm_GlobalTheory_CMCurveCompare_exists_oAct
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_17.hex_28.Thm_GlobalTheory_EtaVal_IntTh_isGen
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_f0.Thm_GlobalTheory_GroupGlue_exists_oAct
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_24.hex_5f.Thm_GlobalTheory_Mum_PowData_isPrimitiveValue_of_ringElement_psiRelation
import Theorems.hex_df.hex_34.Thm_GlobalTheory_PELOfUnif_exists_oAct
import Theorems.hex_3b.hex_b5.Thm_GlobalTheory_PELOfUnif_exists_oAct_unif
import Theorems.hex_4c.hex_66.Thm_GlobalTheory_PelTangent_exists_oAct
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_e5.hex_50.Thm_GlobalTheory_PowerTangent_cls_cube_two
import Theorems.hex_d5.hex_d5.Thm_GlobalTheory_PreUnifLocal_IsQuotIso_isGen
import Theorems.hex_87.hex_07.Thm_GlobalTheory_PsiSign_psi_eq_tau_of_bundle_primitive_for_endomorphism
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_c7.hex_db.Thm_GlobalTheory_RingActData_exists_oAct
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_83.hex_8c.Thm_GlobalTheory_SW_Base_cls_eq_iff
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_dd.hex_81.Thm_GlobalTheory_SharpAdjoint_isLB_linComb
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_TripleDescent_exists_oAct
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_68.hex_59.Thm_GlobalTheory_twistBaseChange_and_valuation_statements
import Theorems.hex_6a.hex_b7.Thm_P2M_GlobalTheory_Mum_Two_over__onTorus_unique_a77c0d17e6a7
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_89.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.PolDeg GlobalTheory.CechPic
open GlobalTheory.Mum.PowData
noncomputable section
open GlobalTheory GlobalTheory.PrimAdj
namespace GlobalTheory.PrimAdj
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (U : Unif (maximalIdeal R) D A G) (f f' : G ⟶ G), IsMonHom f → IsMonHom f' → f * f' = 𝟙 G → AdjCls (cls U.LG.L U.LG.isLB) (cls U.LG.L U.LG.isLB) f f' → cls U.LG.L U.LG.isLB = lam (cls U.LG.L U.LG.isLB) (𝟙 G) f → ∀ (fB : D.toPre.P.A ⟶ D.toPre.P.A) (m : D.toPre.X → D.toPre.X), Over₀ U.toUnifPre U.toUnifPre f fB → OnTorus U.toUnifPre U.toUnifPre f' m → PrimVal D.toPre fB m := by
  intro R _ _ _ hR D A G _ _ hG U f f' hf hf' hff hadj hcls fB m hB hm
  let o := polyAct f
  have aX : o.act xO = f := polyAct_X f
  have aS : o.act (star xO) = f' := polyAct_star f hff
  have hΘ : ∃ t : LB.Gen (Theta G U.LG.L), t.IsGen := ⟨U.cubG.t, U.cubG.isGen⟩
  have adjA := adjCls_all U.LG.isLB hΘ o (by rw [aX, aS]; exact hadj)
  have hros : ∀ a, LBIso (cubeLB G ![fst G G ≫ o.act a, snd G G] U.LG.L)
      (cubeLB G ![fst G G, snd G G ≫ o.act (star a)] U.LG.L) := fun a => by
    have c₁ := GlobalTheory.CechPic.cls_cube_two U.LG.isLB (fst G G ≫ o.act a) (snd G G) (LB.isLB_linComb U.LG.isLB _ _)
    have c₂ := GlobalTheory.CechPic.cls_cube_two U.LG.isLB (fst G G) (snd G G ≫ o.act (star a)) (LB.isLB_linComb U.LG.isLB _ _)
    exact (cls_eq_iff _ _).1 (c₁.trans ((adjA a _ (fst G G) (snd G G)).symm.trans c₂.symm))
  have hprim : LBIso U.LG.L (cubeLB G ![𝟙 G, o.act xO] U.LG.L) := by
    have c₁ := GlobalTheory.CechPic.cls_cube_two U.LG.isLB (𝟙 G) f (LB.isLB_linComb U.LG.isLB _ _)
    rw [aX]
    exact (cls_eq_iff _ _).1 (hcls.trans c₁.symm)
  have := hR.2
  obtain ⟨oA, hA⟩ := GlobalTheory.PELOfUnif.exists_oAct_unif U.toUnifPre o hros
  obtain ⟨-, h1, h2, h3, h4⟩ := GlobalTheory.twistBaseChange_and_valuation_statements
  obtain ⟨md, oD, lin⟩ := GlobalTheory.RingActData.exists_oAct GlobalTheory.firstFiveLaws h1 h2 h3 h4 R (maximalIdeal R) hR.1 D A G hG U
    PolyO oA o hA hros
  have pv := isPrimitiveValue_of_ringElement_psiRelation (GlobalTheory.PsiSign.psi_eq_tau_of_bundle_primitive_for_endomorphism R hR D A G hG U PolyO oD oA o lin hros xO xO_add_star hprim)
  have uq := over₀_onTorus_unique R (maximalIdeal R) hR.1 D D A A G G U.toUnifPre U.toUnifPre f
  have eB : fB = oD.onB.act xO := uq.1 _ _ hB fun e => by
    have := lin.q_lin e xO
    rwa [aX] at this
  have uq' := over₀_onTorus_unique R (maximalIdeal R) hR.1 D D A A G G U.toUnifPre U.toUnifPre f'
  have eM : m = fun y => xO • y := uq'.2 _ _ hm fun e => by
    obtain ⟨t, ht, he⟩ := lin.i_lin e (star xO)
    rw [star_star, aS] at *
    exact ⟨t, ht, he⟩
  subst eB eM
  exact pv
end GlobalTheory.PrimAdj
