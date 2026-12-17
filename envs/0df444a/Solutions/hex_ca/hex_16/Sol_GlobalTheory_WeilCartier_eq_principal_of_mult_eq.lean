-- Prove2me | solution 1 for GlobalTheory.WeilCartier.eq_principal_of_mult_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:55:48.676071+00:00
-- url     : https://prove2.me/submissions/685a0600-72fc-44bc-abbf-f57a8689e649

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_36.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CodimOneGenerizationStalk
import Definitions.hex_ff.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_MemRangeOfForallHeightOne
import Definitions.hex_8c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegAtOfForallCoheightOne
import Theorems.hex_6a.hex_a5.Thm_GlobalTheory_WeilCartier_unitAt_of_ord_eq_zero
import Theorems.hex_fd.hex_a8.Thm_GlobalTheory_WeilCartier_regAt_of_forall_coheight_one
import Theorems.hex_23.hex_f7.Thm_Formalism_HC_Der_principal
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_87.hex_f6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_mul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_be.hex_00.Thm_GlobalTheory_Cartier_CartierDiv_ext_of_isEqn
import Theorems.hex_81.hex_c1.Thm_GlobalTheory_Cartier_CartierDiv_isEqn_principal
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_e5.hex_ca.Thm_GlobalTheory_Cartier_unitAt_iff
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_06.hex_3f.Thm_GlobalTheory_ProjVar_Var_RegC_exists_nhds
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_TrueGeo_ResReg_regAt
import Theorems.hex_bd.hex_14.Thm_GlobalTheory_TwistGen_exists_nhds
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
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
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal Classical
open MvPolynomial GlobalTheory.ArInt
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.Mean4O GlobalTheory.HermLB
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeilCartier
open GlobalTheory.Cartier
namespace GlobalTheory.WeilCartier
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X], ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme X →
    ∀ (D : GlobalTheory.Cartier.CartierDiv X) (g : X.functionFieldˣ), (∀ z, D.mult z = Scheme.ord (g : X.functionField) z) →
      D = GlobalTheory.Cartier.CartierDiv.principal g := by
  intro X _ _ hN D g hD
  haveI := GlobalTheory.IsNormalScheme.of_pred hN
  refine CartierDiv.ext_of_isEqn fun x => ⟨g, ?_, CartierDiv.isEqn_principal g x⟩
  obtain ⟨h, hh⟩ := D.exists_isEqn x
  obtain ⟨V, hxV, hV⟩ := hh.exists_nhds
  have hne : (g : X.functionField) / h ≠ 0 := div_ne_zero g.ne_zero h.ne_zero
  have hu : ∀ z : X, z ⤳ x → Order.coheight z = 1 → UnitAt z ((g : X.functionField) / h) := by
    intro z hs hz
    have hzV : z ∈ V := hs.mem_open V.isOpen hxV
    have e1 := (hV z hzV).mult_eq
    rw [hD z] at e1
    refine unitAt_of_ord_eq_zero hz hne ?_
    have e2 := Scheme.ord_mul (x := z) hne h.ne_zero
    rw [div_mul_cancel₀ _ h.ne_zero] at e2
    omega
  refine hh.iff_unitAt.2 ((unitAt_iff hne).2 ⟨?_, ?_⟩)
  · exact regAt_of_forall_coheight_one x _ fun z hs hz => (hu z hs hz).regAt
  · exact regAt_of_forall_coheight_one x _ fun z hs hz => (hu z hs hz).inv.regAt
end GlobalTheory.WeilCartier
