-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfLe.hopfLeSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:15:05.476941+00:00
-- url     : https://prove2.me/submissions/77e46086-08f6-437b-8850-b2d33284c7ce

import Mathlib
import Definitions.hex_23.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SlantProductSecondAction
import Definitions.hex_b1.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoboundaryCup1
import Definitions.hex_ae.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoboundaryCup0
import Definitions.hex_f0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValSuccAbove
import Definitions.hex_9d.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFactorOfExactIsField
import Definitions.hex_79.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDualFunctionalsOfLinearIndependent
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_47.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1BoundaryOfBoundary
import Theorems.hex_b5.hex_0a.Thm_GlobalTheory_CompanionTheory_HopfLe_core_step
import Theorems.hex_06.hex_3a.Thm_GlobalTheory_CompanionTheory_HopfLe_chains_finite
import Theorems.hex_c8.hex_d6.Thm_GlobalTheory_CompanionTheory_HopfLe_exists_extend_of_isField
import Theorems.hex_bb.hex_af.Thm_GlobalTheory_CompanionTheory_HopfLe_L1_pullback_naturality
import Theorems.hex_d9.hex_51.Thm_GlobalTheory_CompanionTheory_HopfLe_exact_of_stein
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_a0.hex_18.Thm_GlobalTheory_CatCoh_CoefMap_pullCohomologyOne_class
import Theorems.hex_01.hex_bc.Thm_GlobalTheory_CatCoh_H1_mk_eq_mk
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_0a.hex_c2.Thm_GlobalTheory_CatCoh_H2_mk_eq_mk
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_5b.hex_67.Thm_GlobalTheory_CatCoh_commAlgFunctorCocyclesOne_eq_ker
import Theorems.hex_df.hex_8e.Thm_GlobalTheory_CechDR_Hyp1_mk_eq_mk
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_03.hex_88.Thm_GlobalTheory_CechDR_Hyp2_mk_eq_mk
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_19.hex_01.Thm_GlobalTheory_CompanionTheory_Dict_L0_bijective_cochain
import Theorems.hex_1c.hex_3c.Thm_GlobalTheory_CompanionTheory_Dict_L1_bijective_cochain
import Theorems.hex_63.hex_81.Thm_GlobalTheory_CompanionTheory_Dict_L1_dn_zero_eq_d0_L0
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_CompanionTheory_Dict_L2_bijective_cochain
import Theorems.hex_15.hex_ee.Thm_GlobalTheory_CompanionTheory_Dict_L2_dn_one_eq_d1_L1
import Theorems.hex_33.hex_3b.Thm_GlobalTheory_CompanionTheory_HodgeCx_dn_comp_dn
import Theorems.hex_7d.hex_b8.Thm_GlobalTheory_CompanionTheory_HopfLe_exists_dual_functionals_of_linearIndependent
import Theorems.hex_e0.hex_2c.Thm_GlobalTheory_Cris_ChernExists_mk_eq_mk
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_cf.hex_6b.Thm_GlobalTheory_powGr_mk_eq_mk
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
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HodgeCx
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfLe
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C]
namespace GlobalTheory.CompanionTheory.HopfLe
theorem _root_.solution : CxSt → DictSt → LowSt → HopfLeSt := by
  intro _ _ _ R _ P _ _ F g hR hSt hvan hH x hx
  obtain ⟨D, _, G, π, m, hπ, hprim, hb⟩ := hH
  obtain ⟨T₀, ε, -⟩ := hb trivial
  haveI : Nontrivial R := ⟨hR.exists_pair_ne⟩
  letI : Fintype (Fin 1 ⥤ Pᵒᵖ) := @Fintype.ofFinite _ (chains_finite P 0)
  letI : Fintype (Fin 2 ⥤ Pᵒᵖ) := @Fintype.ofFinite _ (chains_finite P 1)
  have hS := exact_of_stein hSt
  choose f hf using fun i ↦ H1.mk_surjective F (x i)
  choose xt hxt using fun i ↦ (GlobalTheory.CompanionTheory.Dict.L1_bijective_cochain F).2 (f i).1
  have hxc : ∀ i, dn F 1 (xt i) = 0 := fun i ↦ by
    refine (GlobalTheory.CompanionTheory.Dict.L2_bijective_cochain F).1 ?_
    rw [GlobalTheory.CompanionTheory.Dict.L2_dn_one_eq_d1_L1, hxt, map_zero]
    exact LinearMap.mem_ker.1 (commAlgFunctorCocyclesOne_eq_ker F ▸ (f i).2)
  obtain ⟨l, hl⟩ := exists_dual_functionals_of_linearIndependent hR x hx
  have hZ : ∀ t : LinearMap.ker (dn F 1), GlobalTheory.CompanionTheory.Dict.L1 F t.1 ∈ Z1 F := fun t ↦ by
    rw [commAlgFunctorCocyclesOne_eq_ker, LinearMap.mem_ker, ← GlobalTheory.CompanionTheory.Dict.L2_dn_one_eq_d1_L1, LinearMap.mem_ker.1 t.2, map_zero]
  let Φ : LinearMap.ker (dn F 1) →ₗ[R] H1 F :=
    H1.mk F ∘ₗ ((GlobalTheory.CompanionTheory.Dict.L1 F) ∘ₗ (LinearMap.ker (dn F 1)).subtype).codRestrict (Z1 F) hZ
  choose Λ hΛ using fun i ↦ exists_extend_of_isField hR (LinearMap.ker (dn F 1)) (l i ∘ₗ Φ)
  have hΛv : ∀ i (t : Cn F 1) (ht : dn F 1 t = 0), Λ i t = l i (Φ ⟨t, ht⟩) := fun i t ht ↦
    LinearMap.congr_fun (hΛ i) ⟨t, ht⟩
  have hΦx : ∀ j, Φ ⟨xt j, hxc j⟩ = x j := fun j ↦ by
    rw [← hf j]
    exact congrArg (H1.mk F) (Subtype.ext (hxt j))
  have hdd : ∀ y : Cn F 0, dn F 1 (dn F 0 y) = 0 := fun y ↦
    LinearMap.congr_fun (GlobalTheory.CompanionTheory.HodgeCx.dn_comp_dn F 0) y
  have hΦd : ∀ y : Cn F 0, Φ ⟨dn F 0 y, hdd y⟩ = 0 := fun y ↦
    H1.mk_eq_zero.2 ⟨GlobalTheory.CompanionTheory.Dict.L0 F y, (GlobalTheory.CompanionTheory.Dict.L1_dn_zero_eq_d0_L0 F y).symm⟩
  have hΛ0 : ∀ i, Λ i ∘ₗ dn F 0 = 0 := fun i ↦ LinearMap.ext fun y ↦ by
    rw [LinearMap.comp_apply, hΛv i _ (hdd y), hΦd, map_zero]
    rfl
  have hΛ1 : ∀ i, Λ i (xt i) = 1 := fun i ↦ by
    rw [hΛv i _ (hxc i), hΦx, hl, if_pos rfl]
  have hΛn : ∀ i j, i ≠ j → Λ i (xt j) = 0 := fun i j h ↦ by
    rw [hΛv i _ (hxc j), hΦx, hl, if_neg h]
  have hpr : ∀ i, ∃ u, pulln π 1 (pulln (boxL F) 1 (xt i) + pulln (boxR F) 1 (xt i)) - pulln m 1 (xt i) =
      dn G 0 u := fun i ↦ by
    have h := hprim (x i)
    rw [← hf i, CoefMap.pullCohomologyOne_class, CoefMap.pullCohomologyOne_class, CoefMap.pullCohomologyOne_class, ← map_add, CoefMap.pullCohomologyOne_class,
      H1.mk_eq_mk] at h
    obtain ⟨a, ha⟩ := h
    obtain ⟨u, rfl⟩ := (GlobalTheory.CompanionTheory.Dict.L0_bijective_cochain G).2 a
    refine ⟨-u, (GlobalTheory.CompanionTheory.Dict.L1_bijective_cochain G).1 ?_⟩
    rw [map_neg, map_neg, GlobalTheory.CompanionTheory.Dict.L1_dn_zero_eq_d0_L0, ha, map_sub, L1_pullback_naturality, map_add, L1_pullback_naturality, L1_pullback_naturality, L1_pullback_naturality, hxt]
    rw [neg_sub]
    rfl
  obtain ⟨z, w, hz, -, -, -, -, hI⟩ := core_step hR hS π m hπ T₀ ε g xt hxc hpr Λ hΛ0 hΛ1 hΛn g le_rfl
  obtain ⟨y, hy⟩ := hI (by
    obtain ⟨y, hy⟩ := (hvan g le_rfl z).1 hz
    exact ⟨y, hy.symm⟩)
  refine hx.ne_zero (Fin.last g) ?_
  rw [← hf]
  refine H1.mk_eq_zero.2 ⟨GlobalTheory.CompanionTheory.Dict.L0 F y, ?_⟩
  rw [← GlobalTheory.CompanionTheory.Dict.L1_dn_zero_eq_d0_L0, ← hy, hxt]
end GlobalTheory.CompanionTheory.HopfLe
