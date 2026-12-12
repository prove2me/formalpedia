-- Prove2me | solution 1 for GlobalTheory.ConjSeq.isVB_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:10:50.792801+00:00
-- url     : https://prove2.me/submissions/404c80bc-2426-4825-8aa6-bede144d6564

import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_16.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjugateFiltration_730f943eeb300716
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_88.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateFiltrationHodgeSubSecond
import Theorems.hex_a5.hex_19.Thm_GlobalTheory_ConjSeq_RankConj_conjDR_bc
import Theorems.hex_6a.hex_82.Thm_GlobalTheory_ConjSeq_RankConj_conjDR_summand
import Theorems.hex_18.hex_d4.Thm_GlobalTheory_ConjSeq_RankConj_secEquiv_apply
import Theorems.hex_23.hex_24.Thm_GlobalTheory_ConjSeq_RankConj_isFrame
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_64.hex_e8.Thm_GlobalTheory_AdaptedDet_isBaseChange
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_ac.hex_c7.Thm_GlobalTheory_DeRhamSheaf_VB_exists_transition
import Theorems.hex_76.hex_ed.Thm_GlobalTheory_DeRhamSheaf_VB_isAbelianScheme_onAff
import Theorems.hex_e9.hex_09.Thm_GlobalTheory_DeRhamSheaf_VB_smooth_onAff
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_cd.hex_46.Thm_GlobalTheory_IsInvariantSection_basicOpen_le
import Theorems.hex_dc.hex_22.Thm_GlobalTheory_IsLatticeEmb_isBaseChange
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_Published_AbelianDeRham_Free_prim
import Theorems.hex_8f.hex_94.Thm_GlobalTheory_QCoh_mem_primeCompl_primeIdealOf_iff
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_0a.hex_25.Thm_GlobalTheory_UU_TowerEx_exists_transition
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_34.hex_16.Thm_GlobalTheory_VB_natCast_eq_zero
import Theorems.hex_6e.hex_65.Thm_GlobalTheory_VB_nonempty_basis_of_localizedModule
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
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.DeRham GlobalTheory.DeRhamSheaf TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ConjSeq
open GlobalTheory.Published.AbelianDeRham (bcMor)
open GlobalTheory.DeRhamSheaf.VB (exists_transition isAbelianScheme_onAff smooth_onAff)
open RankConj
namespace GlobalTheory.ConjSeq
theorem _root_.solution : GlobalTheory.Published.ConjugateFiltration → GlobalTheory.CovTop.Hypotheses2 → ∀ (p : ℕ) [Fact p.Prime]
    {T : Scheme.{0}} [Algebra (ZMod p) Γ(T, ⊤)] (A : Over T) [GrpObj A]
    (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ (H : T.Modules)
    (e : ∀ (V : T.Opens) (hV : IsAffineOpen V), Γ(H, V) ≃ₗ[Γ(T, V)] primDR (onAff A hV)),
    IsDRIso A H e →
    ∀ C : GlobalTheory.VB.Sub H, (∀ (V : T.Opens) (hV : IsAffineOpen V) (s : Γ(H, V)),
      s ∈ C.sec V ↔ e V hV s ∈ GlobalTheory.ConjSeq.conjDR p Γ(T, V)
        (GlobalTheory.SS.FrobField.cast_zero (GlobalTheory.VB.natCast_eq_zero T p (ZMod p)) V) (onAff A hV)) →
    GlobalTheory.VB.IsVB C.toMod g := by
  intro hCF hP2 p _ T _ A _ g hA hg H E hE C hC x
  have hT : (p : Γ(T, ⊤)) = 0 := GlobalTheory.VB.natCast_eq_zero T p (ZMod p)
  have hBC := hP2.p5.2.2.1
  obtain ⟨V, hV, hxV, -⟩ := GlobalTheory.QCoh.exists_affine_mem_le (U := ⊤) x trivial
  obtain ⟨hfin, hproj, -⟩ := GlobalTheory.Published.AbelianDeRham.Free.prim hP2.p5.1
    (isAbelianScheme_onAff A hA hV) (smooth_onAff A hg hV)
  obtain ⟨⟨N, hN⟩, hrk⟩ := conjDR_summand p hCF (GlobalTheory.SS.FrobField.cast_zero hT V) (onAff A hV)
    (isAbelianScheme_onAff A hA hV) (smooth_onAff A hg hV)
  set P := conjDR p Γ(T, V) (GlobalTheory.SS.FrobField.cast_zero hT V) (onAff A hV) with hPdef
  haveI : Module.Finite Γ(T, V) P :=
    Module.Finite.of_surjective (Submodule.linearProjOfIsCompl P N hN)
      fun y => ⟨y, Submodule.linearProjOfIsCompl_apply_left hN y⟩
  haveI : Module.Projective Γ(T, V) P :=
    Module.Projective.of_split P.subtype (Submodule.linearProjOfIsCompl P N hN)
      (LinearMap.ext fun y => Submodule.linearProjOfIsCompl_apply_left hN y)
  haveI : Module.FinitePresentation Γ(T, V) P := Module.finitePresentation_of_projective _ _
  obtain ⟨y, rfl⟩ : ∃ y : V, y.1 = x := ⟨⟨x, hxV⟩, rfl⟩
  set q := hV.primeIdealOf y
  haveI : Module.Free (Localization.AtPrime q.asIdeal) (LocalizedModule q.asIdeal.primeCompl P) :=
    Module.mem_freeLocus.1 (by rw [Module.freeLocus_eq_univ]; trivial)
  have hr : Module.finrank (Localization.AtPrime q.asIdeal)
      (LocalizedModule q.asIdeal.primeCompl P) = g := hrk q
  obtain ⟨r, hr', b', -⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    q.asIdeal.primeCompl (LocalizedModule.mkLinearMap q.asIdeal.primeCompl P)
    (Localization.AtPrime q.asIdeal) (Module.finBasisOfFinrankEq _ _ hr)
  have hD := hV.basicOpen r
  letI := resAlg (T.basicOpen_le r)
  obtain ⟨φ, hφ, -⟩ := exists_transition A hV hD (T.basicOpen_le r)
  have hbc : (bcMor hφ).IsBC :=
    (hBC _ (onAff A hV) g (isAbelianScheme_onAff A hA hV) (smooth_onAff A hg hV) _
      (onAff A hD) φ hφ).1
  haveI := hV.isLocalization_basicOpen r
  haveI : IsLocalizedModule (Submonoid.powers r)
      (TensorProduct.mk Γ(T, V) Γ(T, T.basicOpen r) P 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers r) Γ(T, T.basicOpen r) _).2
      (TensorProduct.isBaseChange _ _ _)
  obtain ⟨c0⟩ := GlobalTheory.VB.nonempty_basis_of_localizedModule Γ(T, T.basicOpen r) (.powers r)
    (TensorProduct.mk Γ(T, V) Γ(T, T.basicOpen r) P 1) b'
  have hspan := conjDR_bc p (GlobalTheory.SS.FrobField.cast_zero hT V)
    (GlobalTheory.SS.FrobField.cast_zero hT (T.basicOpen r)) hφ hbc
  let c := (c0.map (bcSubEquiv hbc hN)).map (LinearEquiv.ofEq _ _ hspan.symm)
  let σ : Fin g → Γ(C.toMod, T.basicOpen r) := fun i => (secEquiv hT A E C hC _ hD).symm (c i)
  refine ⟨T.basicOpen r, σ, (GlobalTheory.QCoh.mem_primeCompl_primeIdealOf_iff hV y r).1 hr',
    isFrame hT A E C hC hCF hBC hA hg hE hD c σ fun i => ?_⟩
  apply (E _ hD).injective
  rw [LinearEquiv.apply_symm_apply, ← secEquiv_apply hT A E C hC, LinearEquiv.apply_symm_apply]
end GlobalTheory.ConjSeq
