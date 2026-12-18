-- Prove2me | solution 1 for GlobalTheory.TriFrame.exists_flagPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T00:20:36.066739+00:00
-- url     : https://prove2.me/submissions/9b847b2b-30b0-4db7-aa3d-71ea0e9a6bb5

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_9f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagOfTriangularFramesStatement
import Definitions.hex_5f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularFrameGradedPieceStatement
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleClassOfTriangularFrameStatement
import Definitions.hex_79.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoTriangularLineClassesStatement
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorizationThroughSubbundleStatement
import Definitions.hex_26.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagPairGenericIsoStatement
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivSymmPair
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_66.hex_42.Thm_GlobalTheory_FlagChain_Le_trans
import Theorems.hex_0b.hex_df.Thm_GlobalTheory_FlagChain_Same_trans
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_FlagLocal_Same_trans
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_T_exists_factorization_through_subbundle
import Theorems.hex_80.hex_06.Thm_GlobalTheory_T_exists_flag_of_triangular_frames
import Theorems.hex_02.hex_6d.Thm_GlobalTheory_T_exists_flag_pair_generic_iso
import Theorems.hex_d2.hex_24.Thm_GlobalTheory_T_generic_iso_triangular_line_classes
import Theorems.hex_3e.hex_6d.Thm_GlobalTheory_T_line_bundle_class_of_triangular_frame
import Theorems.hex_e6.hex_2d.Thm_GlobalTheory_T_triangular_frame_graded_piece
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_e5.hex_15.Thm_GlobalTheory_TriFrame_isTri_self
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open GlobalTheory GlobalTheory.TriFrame
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O}
namespace GlobalTheory.TriFrame
theorem _root_.solution {A : B.X.Opens} (hA : genericPoint B.X ∈ A) {E E' : B.X.Modules} (ψ : E' ⟶ E)
    [IsIso (B.genRes.map ψ)] {r : ℕ} {s : Fin r → Γ(E', A)} (hs' : IsFrame s) (hs : IsFrame fun i => ψ.app A (s i))
    {L L' : Fin r → LB B.X} (hL : ∀ i, (L i).IsLB) (hL' : ∀ i, (L' i).IsLB) {ρ : ∀ i k, Γ(B.X, A ⊓ (L i).U k)}
    {ρ' : ∀ i k, Γ(B.X, A ⊓ (L' i).U k)} (hρ : ∀ i, IsGenOn A (L i) (ρ i)) (hρ' : ∀ i, IsGenOn A (L' i) (ρ' i))
    (hT : Tri hs L ρ) (hT' : Tri hs' L' ρ') :
    ∃ P : Vert.Model.FlagPair (Vert.Model.GenIso.ofHom ψ) r, ∀ i,
      CechPic.cls _ (P.fl.isLB_root i) = CechPic.cls _ (hL i) ∧ CechPic.cls _ (P.fl'.isLB_root i) = CechPic.cls _ (hL' i) ∧
      ∀ D : VertDiv B, IsRatio A D (L i) (L' i) (ρ i) (ρ' i) → (P.div i).cls = D.cls := by
  obtain ⟨fl, hfl⟩ := GlobalTheory.T.exists_flag_of_triangular_frames B.X A E r _ hs hA fun x =>
    have ⟨V, e, _, _, h₁, h₂, h₃, _⟩ := hT x; ⟨V, e, h₁, h₂, h₃⟩
  obtain ⟨fl', hfl'⟩ := GlobalTheory.T.exists_flag_of_triangular_frames B.X A E' r _ hs' hA fun x =>
    have ⟨V, e, _, _, h₁, h₂, h₃, _⟩ := hT' x; ⟨V, e, h₁, h₂, h₃⟩
  choose t ht hti using hfl A _ hs (isTri_self hs)
  choose t' ht' hti' using hfl' A _ hs' (isTri_self hs')
  choose a ha using fun i => GlobalTheory.T.exists_factorization_through_subbundle B.X A (fl.F i) (fl'.F i) E (fl.ι i) (fl'.ι i ≫ ψ) i (t' i) hA
    (fl.isSubbundle i) (ht' i) fun j => ⟨t i j, (hti i j).trans (congrArg (ψ.app A) (hti' i j).symm)⟩
  obtain ⟨P, rfl, rfl, hP⟩ := GlobalTheory.T.exists_flag_pair_generic_iso O B E E' ψ r fl fl' a ha
  refine ⟨P, fun i => ?_⟩
  obtain ⟨φ, b, h₁, h₂, h₃⟩ := hP i
  let u : Γ(P.fl'.F i.succ, A) := t' i.succ (Fin.last i)
  have hu : (P.fl'.ι i.succ).app A u = s i := hti' i.succ (Fin.last i)
  have hau : (P.fl.ι i.succ).app A ((a i.succ).app A u) = ψ.app A (s i) :=
    (congrArg (fun f => f.app A u) (ha i.succ)).trans (congrArg (ψ.app A) hu)
  obtain ⟨σ', T'⟩ := GlobalTheory.T.triangular_frame_graded_piece B.X A E' r s hs' L' ρ' P.fl' hT' hfl' i u hu
  obtain ⟨σ, T⟩ := GlobalTheory.T.triangular_frame_graded_piece B.X A E r _ hs L ρ P.fl hT hfl i _ hau
  refine ⟨GlobalTheory.T.line_bundle_class_of_triangular_frame B.X A _ _ σ _ (hL i) _ hA (hρ i) T (P.fl.isVB_gr i),
    GlobalTheory.T.line_bundle_class_of_triangular_frame B.X A _ _ σ' _ (hL' i) _ hA (hρ' i) T' (P.fl'.isVB_gr i), fun D hD => ?_⟩
  have e : (P.fl.π i).app A ((a i.succ).app A u) = b.app A ((P.fl'.π i).app A u) :=
    (congrArg (fun f => f.app A u) h₂).symm
  revert σ T
  rw [e]
  intro σ T
  rw [h₃]
  exact GlobalTheory.T.generic_iso_triangular_line_classes O B A _ _ _ _ b φ h₁ hA _ σ' σ _ _ _ _ (hρ i) (hρ' i) T T' D hD
end GlobalTheory.TriFrame
