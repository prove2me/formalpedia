-- Prove2me | solution 1 for GlobalTheory.LinePow.cls_div_powHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:29:01.184484+00:00
-- url     : https://prove2.me/submissions/704a1aab-0972-462e-a9e7-4e48714a787e

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_57.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomOfSecSecPowAppChartSec
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobCokernelSmulHomPow
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationMapMono
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoDivisorClassIsoInvariant
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_6f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneCokernelKilled
import Theorems.hex_de.hex_9a.Thm_GlobalTheory_LinePow_isIso_powHom_zero
import Theorems.hex_ce.hex_bc.Thm_GlobalTheory_LinePow_exists_det_powHom
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_f0.hex_b5.Thm_GlobalTheory_LinePow_isVB_powMod
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_93.hex_62.Thm_GlobalTheory_UnifParts_cls_eq
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_Vert_Model_GenIso_cls_div_of_isIso
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_Vert_Model_GenIso_eqn_div_of_hom
import Theorems.hex_a4.hex_ee.Thm_GlobalTheory_Vert_VertDiv_Extends_cls_eq
import Theorems.hex_32.hex_35.Thm_GlobalTheory_Vert_VertDiv_IsIsom_cls_eq
import Theorems.hex_eb.hex_b3.Thm_GlobalTheory_Vert_VertDiv_IsSum_cls_eq
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero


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
open GlobalTheory GlobalTheory.LinePow
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.VB (IsVB IsFrame Chart det)
open GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.CechPic
open GlobalTheory.Vert.Model (GenIso FlagPair)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : GlobalTheory.Vert.Model O}
  {E E' : B.X.Modules} (hE : IsVB E 1) (hE' : IsVB E' 1) (ψ : E' ⟶ E)
namespace GlobalTheory.LinePow
theorem _root_.solution [IsIso (B.genRes.map ψ)] (n : ℕ) :
    haveI := isIso_pullback_powHom B.gen.ι hE hE' ψ n
    ((GenIso.ofHom (powHom hE hE' ψ n)).div (isVB_powMod hE n) (isVB_powMod hE' n)).cls =
      n • ((GenIso.ofHom ψ).div hE hE').cls := by
  induction n with
  | zero =>
    have := isIso_powHom_zero hE hE' ψ
    rw [zero_smul]
    exact GenIso.cls_div_of_isIso _ _ (ψ := powHom hE hE' ψ 0) rfl
  | succ n ih =>
    rw [succ_nsmul, ← ih]
    refine VertDiv.IsSum.cls_eq fun i j k => ?_
    obtain ⟨d, d'⟩ := i
    obtain ⟨c, c'⟩ := j
    obtain ⟨e, e'⟩ := k
    have h₁ : d.U ⊓ d'.U ⊓ (c.U ⊓ c'.U) ⊓ (e.U ⊓ e'.U) ≤ d.U ⊓ d'.U := inf_le_left.trans inf_le_left
    have h₂ : d.U ⊓ d'.U ⊓ (c.U ⊓ c'.U) ⊓ (e.U ⊓ e'.U) ≤ c.U ⊓ c'.U := inf_le_left.trans inf_le_right
    have h₃ : d.U ⊓ d'.U ⊓ (c.U ⊓ c'.U) ⊓ (e.U ⊓ e'.U) ≤ e.U ⊓ e'.U := inf_le_right
    obtain ⟨u, hu⟩ := exists_det_powHom hE hE' ψ n c c' d d' (h₂.trans inf_le_left)
      (h₂.trans inf_le_right) (h₁.trans inf_le_left) (h₁.trans inf_le_right)
    obtain ⟨v, hv⟩ := exists_det_powHom hE hE' ψ (n + 1) c c' e e' (h₂.trans inf_le_left)
      (h₂.trans inf_le_right) (h₃.trans inf_le_left) (h₃.trans inf_le_right)
    refine ⟨v * u⁻¹, (GenIso.eqn_div_of_hom _ _ (ψ := powHom hE hE' ψ (n + 1)) rfl e e' le_rfl h₃).trans
      (Eq.trans ?_ (congrArg _ (congrArg₂ (· * ·)
        (GenIso.eqn_div_of_hom _ _ (ψ := powHom hE hE' ψ n) rfl d d' le_rfl h₁)
        (GenIso.eqn_div_of_hom _ _ (ψ := ψ) rfl c c' le_rfl h₂))).symm)⟩
    refine Eq.trans ?_ ((map_mul _ _ _).trans (congrArg _ (map_mul _ _ _)))
    refine congrArg _ ?_
    rw [hu, hv, pow_succ]
    exact (show ∀ {R : Type} [CommRing R] (s t : Rˣ) (a b : R), s.val * (a * b) = (s * t⁻¹).val * (t * a * b)
      from fun s t a b => by
        rw [Units.val_mul, mul_assoc, mul_assoc, Units.inv_mul_cancel_left]) _ _ _ _
end GlobalTheory.LinePow
