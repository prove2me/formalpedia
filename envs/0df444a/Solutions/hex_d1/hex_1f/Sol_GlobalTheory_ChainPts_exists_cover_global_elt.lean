-- Prove2me | solution 1 for GlobalTheory.ChainPts.exists_cover_global_elt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T00:33:25.399768+00:00
-- url     : https://prove2.me/submissions/914c14fa-916b-4d3e-8a5b-ecec2200e8e5

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_4e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRootStatement
import Definitions.hex_e2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeNonzeroInFunctionField
import Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelRootsOfUnity
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_dc.hex_76.Thm_GlobalTheory_BplusDescent_exists_normalization_in
import Theorems.hex_27.hex_a7.Thm_GlobalTheory_BplusDescent_mem_ringOver
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_6f.hex_23.Thm_GlobalTheory_HermTools_IsFull_finiteDimensional
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ea.hex_a8.Thm_GlobalTheory_OmegaHT_preimage_le_iSup_affOp
import Theorems.hex_c3.hex_49.Thm_GlobalTheory_OmegaHT_resG_resG_root
import Theorems.hex_88.hex_10.Thm_GlobalTheory_PeriodCompare_finiteDimensional
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
open GlobalTheory.GroupBplus GlobalTheory.BplusDescent
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChainPts
namespace GlobalTheory.ChainPts
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (B : GlobalTheory.Vert.Model O) (hB : GlobalTheory.IsNormalScheme B.X) (ρ : Kbar B.X)
    (hm : ∀ U : AffOp B.X, ρ ∈ integralClosure Γ(B.X, U.1) (Kbar B.X)) :
    ∃ (B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B) (γ : ∀ U : AffOp B.X, Γ(B'.X, f.f ⁻¹ᵁ U.1) →+* U.Bp)
      (π : Γ(B'.X, ⊤)), GlobalTheory.IsNormalScheme B'.X ∧ f.relDim = 0 ∧ (∀ U, Function.Injective (γ U)) ∧
      ∀ U : AffOp B.X, (γ U (resG B'.X le_top π) : Kbar B.X) = ρ := by
  let K' : IntermediateField B.X.functionField (Kbar B.X) := IntermediateField.adjoin B.X.functionField {ρ}
  have hK : FiniteDimensional B.X.functionField K' :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ρ)
  obtain ⟨B', f, γ, hN, hd, -, hinj, -, hres, hrange⟩ := exists_normalization_in O B hB K' hK
  have hex : ∀ U : AffOp B.X, ∃ x : Γ(B'.X, f.f ⁻¹ᵁ U.1), (γ U x : Kbar B.X) = ρ := fun U => by
    have h1 : (⟨ρ, hm U⟩ : U.Bp) ∈ (γ U).range := by
      rw [hrange, mem_ringOver]
      exact IntermediateField.mem_adjoin_simple_self _ ρ
    obtain ⟨x, hx⟩ := h1
    exact ⟨x, congrArg Subtype.val hx⟩
  choose x hx using hex
  have hxres : ∀ (U U' : AffOp B.X) (hle : U'.1 ≤ U.1), resG B'.X (f.f.preimage_mono hle) (x U) = x U' := by
    intro U U' hle
    apply hinj U'
    apply Subtype.ext
    rw [hx U', ← hx U]
    exact congrArg Subtype.val (hres U U' hle (x U))
  have hcov : (⊤ : B'.X.Opens) ≤ ⨆ U : {U : AffOp B.X // U.1 ≤ ⊤}, f.f ⁻¹ᵁ U.1.1 :=
    GlobalTheory.OmegaHT.preimage_le_iSup_affOp f.f ⊤
  obtain ⟨π, hπ⟩ := GlobalTheory.LB.exists_fun_of_cover (V := ⊤) (fun U : {U : AffOp B.X // U.1 ≤ ⊤} => f.f ⁻¹ᵁ U.1.1)
    (fun _ => le_top) hcov (fun U => x U.1) (fun U U' => by
      refine GlobalTheory.LB.fun_ext_of_cover (fun W : {W : AffOp B.X // W.1 ≤ U.1.1 ⊓ U'.1.1} => f.f ⁻¹ᵁ W.1.1)
        (fun W => f.f.preimage_mono W.2) (GlobalTheory.OmegaHT.preimage_le_iSup_affOp f.f (U.1.1 ⊓ U'.1.1)) fun W => ?_
      exact ((GlobalTheory.OmegaHT.resG_resG_root _ _ _).trans (hxres U.1 W.1 (W.2.trans inf_le_left))).trans
        ((GlobalTheory.OmegaHT.resG_resG_root _ _ _).trans (hxres U'.1 W.1 (W.2.trans inf_le_right))).symm)
  exact ⟨B', f, γ, π, hN, hd, hinj, fun U => by rw [hπ ⟨U, le_top⟩]; exact hx U⟩
end GlobalTheory.ChainPts
