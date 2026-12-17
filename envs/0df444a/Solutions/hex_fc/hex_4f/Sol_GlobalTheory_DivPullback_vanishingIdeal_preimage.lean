-- Prove2me | solution 1 for GlobalTheory.DivPullback.vanishingIdeal_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:25:53.078033+00:00
-- url     : https://prove2.me/submissions/40895aee-721f-48dd-b4d0-3ba929e5ad3b

import Mathlib
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_1e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorNormPullbackComponent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0f.hex_c9.Thm_GlobalTheory_isReduced_algebra_of_smooth_of_isReduced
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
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
open AlgebraicGeometry CategoryTheory TopologicalSpace
open GlobalTheory GlobalTheory.DivPullback
namespace GlobalTheory.DivPullback
theorem _root_.solution {X S : Scheme.{0}} (f : X ⟶ S) [Smooth f] (C : Closeds S) (U : S.affineOpens)
    (t : Γ(S, U.1)) (ht : (Scheme.IdealSheafData.vanishingIdeal C).ideal U = Ideal.span {t}) (V : X.affineOpens)
    (e : V.1 ≤ f ⁻¹ᵁ U.1) :
    (Scheme.IdealSheafData.vanishingIdeal (C.preimage f.continuous)).ideal V = Ideal.span {f.appLE U.1 V.1 e t} := by
  have hU : IsAffineOpen U.1 := U.2
  have hV : IsAffineOpen V.1 := V.2
  have hC : hU.fromSpec ⁻¹' (C : Set S) = PrimeSpectrum.zeroLocus {t} := by
    rw [← PrimeSpectrum.zeroLocus_span, ← ht, Scheme.IdealSheafData.vanishingIdeal_ideal,
      PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact (C.isClosed.preimage hU.fromSpec.continuous).closure_eq.symm
  have hset : hV.fromSpec ⁻¹' ((C.preimage f.continuous : Closeds X) : Set X) =
      PrimeSpectrum.zeroLocus {f.appLE U.1 V.1 e t} := by
    ext q
    have h1 : f (hV.fromSpec q) = hU.fromSpec (Spec.map (f.appLE U.1 V.1 e) q) := by
      rw [← Scheme.Hom.comp_apply, ← IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e, Scheme.Hom.comp_apply]
    change f (hV.fromSpec q) ∈ (C : Set S) ↔ _
    rw [h1, ← Set.mem_preimage, hC]
    refine Set.singleton_subset_iff.trans (Iff.trans ?_ Set.singleton_subset_iff.symm)
    exact Iff.rfl
  have hrad : (Ideal.span {f.appLE U.1 V.1 e t}).IsRadical := by
    have h0 : (Ideal.span {t}).IsRadical := by
      rw [← ht, Scheme.IdealSheafData.vanishingIdeal_ideal]
      exact PrimeSpectrum.isRadical_vanishingIdeal _
    have hs := f.smooth_appLE hU hV e
    algebraize [(f.appLE U.1 V.1 e).hom]
    have : _root_.IsReduced (Γ(S, U.1) ⧸ Ideal.span {t}) := (Ideal.isRadical_iff_quotient_reduced _).1 h0
    have : _root_.IsReduced (TensorProduct Γ(S, U.1) (Γ(S, U.1) ⧸ Ideal.span {t}) Γ(X, V.1)) :=
      GlobalTheory.isReduced_algebra_of_smooth_of_isReduced (Γ(S, U.1) ⧸ Ideal.span {t}) _
    have e1 : Ideal.map (algebraMap Γ(S, U.1) Γ(X, V.1)) (Ideal.span {t}) = Ideal.span {f.appLE U.1 V.1 e t} := by
      rw [Ideal.map_span, Set.image_singleton]; rfl
    rw [Ideal.isRadical_iff_quotient_reduced, ← e1]
    let ψ : (Γ(X, V.1) ⧸ Ideal.map (algebraMap Γ(S, U.1) Γ(X, V.1)) (Ideal.span {t})) ≃+*
        TensorProduct Γ(S, U.1) (Γ(S, U.1) ⧸ Ideal.span {t}) Γ(X, V.1) :=
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Γ(X, V.1) (Ideal.span {t})).toRingEquiv.trans
        (Algebra.TensorProduct.comm Γ(S, U.1) Γ(X, V.1) _).toRingEquiv
    exact isReduced_of_injective ψ.toRingHom ψ.injective
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  refine (congrArg PrimeSpectrum.vanishingIdeal hset).trans ?_
  rw [← PrimeSpectrum.zeroLocus_span, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hrad.radical]
end GlobalTheory.DivPullback
