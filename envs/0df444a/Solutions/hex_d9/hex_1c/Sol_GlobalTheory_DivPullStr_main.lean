-- Prove2me | solution 1 for GlobalTheory.DivPullStr.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:45:25.056157+00:00
-- url     : https://prove2.me/submissions/6bbbc5ff-b0ac-478e-9fef-c2af3301a357

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_c9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackTwistedSectionIsoStatement
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_f7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackVerticalDivisorIso
import Theorems.hex_a6.hex_ee.Thm_GlobalTheory_DivPullStr_resG_appLE
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7b.hex_ce.Thm_GlobalTheory_AbLaw_LbSheafModel_pullback_unit
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_85.hex_7f.Thm_GlobalTheory_Adelic_LinSys_comp_str
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_11.hex_60.Thm_GlobalTheory_SameZeroScheme_resG_appLE
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_7b.hex_6e.Thm_GlobalTheory_T_pullback_twisted_section_iso
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_cc.hex_05.Thm_GlobalTheory_Twist_isQuasicoherent_twist
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_26.hex_d8.Thm_GlobalTheory_ZH_LocThetaConv_resG_appLE
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_75.hex_4e.Thm_GlobalTheory_ZM_Amp_comp_str
import Theorems.hex_08.hex_04.Thm_GlobalTheory_ZM_LocalCoord_resG_appLE
import Theorems.hex_10.hex_ad.Thm_GlobalTheory_isMulBy_cutHom
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.Twist
open GlobalTheory GlobalTheory.DivPullStr
namespace GlobalTheory.DivPullStr
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B) (I : B.effVert), Nonempty ((Scheme.Modules.pullback f.f).obj (divMod I.1) ≅ divMod (GlobalTheory.Vert.Model.effPull f.comp_str I).1) := by
  intro O _ _ _ B B' f I
  set D := Model.effData I with hD
  have hk : D.KeepsRegular f.f := Model.keepsRegular f.comp_str (Model.idealSheaf_effData I)
  have hL' : (D.lb.pull f.f).IsLB := Semi.LB.isLB_pull D.isLB_lb f.f
  obtain ⟨e₁⟩ := nonempty_cut_iso D
  rw [Model.idealSheaf_effData] at e₁
  obtain ⟨e₂⟩ := GlobalTheory.T.pullback_twisted_section_iso f.f (GlobalTheory.structureModule B.X) D.isLB_lb D.canonical hL'
  obtain ⟨eO⟩ := AbLaw.LbSheafModel.pullback_unit (X := B.X) f.f
  let G := (Scheme.Modules.pullback f.f).obj (GlobalTheory.structureModule B.X)
  haveI : G.IsQuasicoherent := isQuasicoherent_pullback f.f _
  haveI := Twist.isQuasicoherent_twist (F := G) (isLB_lbZPow hL' (-1))
  let φ : twistZ G (D.lb.pull f.f) (-1) ⟶ GlobalTheory.structureModule B'.X :=
    cutHom G hL' (secPull D.canonical f.f) ≫ eO.hom
  have hM : IsMulBy φ (D.pull f.f hk).canonical := by
    intro i V h
    have h' : V ≤ (D.lb.pull f.f).U (fun _ => i) := fun y hy => mem_pull.2 (h hy)
    obtain ⟨e, he⟩ := isMulBy_cutHom G hL' (secPull D.canonical f.f) (fun _ => i) V h'
    refine ⟨e ≪≫ₗ LB.appLinearEquiv eO V, fun t => ?_⟩
    have hs : resG B'.X h' ((secPull D.canonical f.f).f (fun _ => i)) =
        resG B'.X h ((D.pull f.f hk).canonical.f i) := by
      exact resG_appLE f.f (D.U i) _ V _ h' h (D.f i)
    change eO.hom.app V ((cutHom G hL' (secPull D.canonical f.f)).app V t) = _
    rw [he, hs]
    exact (LB.appLinearEquiv eO V).map_smul _ _
  obtain ⟨e₃⟩ := nonempty_cokernel_iso (D.pull f.f hk) hM
  have hI : (D.pull f.f hk).idealSheaf = (GlobalTheory.Vert.Model.effPull f.comp_str I).1 := by
    rw [EffCartierData.idealSheaf_pull, hD, Model.idealSheaf_effData]; rfl
  rw [hI] at e₃
  exact ⟨(Scheme.Modules.pullback f.f).mapIso e₁.symm ≪≫ e₂ ≪≫ (cokernelCompIsIso _ _).symm ≪≫ e₃⟩
end GlobalTheory.DivPullStr
