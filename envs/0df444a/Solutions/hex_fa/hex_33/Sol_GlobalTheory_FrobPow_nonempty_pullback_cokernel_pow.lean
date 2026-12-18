-- Prove2me | solution 1 for GlobalTheory.FrobPow.nonempty_pullback_cokernel_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:31:32.487371+00:00
-- url     : https://prove2.me/submissions/c895f279-3fbc-4e84-a86b-2095943c114a

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobCokernelSmulHomPow
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationMapMono
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_e9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoFlagLiftExists
import Definitions.hex_27.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPresentationExists
import Theorems.hex_2c.hex_c5.Thm_GlobalTheory_FrobPow_powHom_app_powSec
import Theorems.hex_ed.hex_59.Thm_GlobalTheory_FrobPow_pullMap_app_pullSec
import Theorems.hex_79.hex_fd.Thm_GlobalTheory_FrobPow_exists_iso_pull
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_3b.hex_8f.Thm_GlobalTheory_IsoValConst_exists_iso_pull
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LB
open GlobalTheory GlobalTheory.FrobPow
variable {X Y : Scheme.{0}}
variable {L M : LB X}
variable (n : ℕ) {π ι : Y ⟶ X} (hpre : ∀ V : X.Opens, π ⁻¹ᵁ V = ι ⁻¹ᵁ V)
  (hpow : ∀ (U : X.Opens) (W : Y.Opens) (e : W ≤ π ⁻¹ᵁ U) (e' : W ≤ ι ⁻¹ᵁ U) (a : Γ(X, U)),
    (π.appLE U W e).hom a = (ι.appLE U W e').hom a ^ n)
include hpre hpow
namespace GlobalTheory.FrobPow
theorem _root_.solution (hL : L.IsLB) (hM : M.IsLB) (φ : toMod L ⟶ toMod M) :
    Nonempty ((Scheme.Modules.pullback ι).obj (cokernel (powHom n hL φ)) ≅
      (Scheme.Modules.pullback π).obj (cokernel φ)) := by
  obtain ⟨eL, hL'⟩ := exists_iso_pull n hpre hpow L
  obtain ⟨eM, hM'⟩ := exists_iso_pull n hpre hpow M
  have nat : pullMap hL hM π φ ≫ eM.hom =
      eL.hom ≫ pullMap (isLB_pwN n hL) (isLB_pwN n hM) ι (powHom n hL φ) := by
    refine (bijective_toPushforward_comp hL π _).1 ?_
    ext V s
    change eM.hom.app (π ⁻¹ᵁ V) ((pullMap hL hM π φ).app (π ⁻¹ᵁ V) (pullSec L π V s)) =
      (pullMap (isLB_pwN n hL) (isLB_pwN n hM) ι (powHom n hL φ)).app (π ⁻¹ᵁ V)
        (eL.hom.app (π ⁻¹ᵁ V) (pullSec L π V s))
    rw [pullMap_app_pullSec, hM', hL', app_modRes, pullMap_app_pullSec, powHom_app_powSec]
  have e₁ : (Scheme.Modules.pullback π).obj (cokernel φ) ≅ cokernel (pullMap hL hM π φ) :=
    PreservesCokernel.iso (Scheme.Modules.pullback π) _ ≪≫
      cokernel.mapIso _ _ (pullbackIso hL π) (pullbackIso hM π) (by rw [pullMap, Iso.hom_inv_id_assoc])
  have e₂ : (Scheme.Modules.pullback ι).obj (cokernel (powHom n hL φ)) ≅
      cokernel (pullMap (isLB_pwN n hL) (isLB_pwN n hM) ι (powHom n hL φ)) :=
    PreservesCokernel.iso (Scheme.Modules.pullback ι) _ ≪≫
      cokernel.mapIso _ _ (pullbackIso (isLB_pwN n hL) ι) (pullbackIso (isLB_pwN n hM) ι)
        (by rw [pullMap, Iso.hom_inv_id_assoc])
  exact ⟨e₂ ≪≫ (cokernel.mapIso _ _ eL eM nat).symm ≪≫ e₁.symm⟩
end GlobalTheory.FrobPow
