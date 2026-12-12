-- Prove2me | solution 1 for GlobalTheory.BdDim.exists_point_of_trivial_O1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:42:42.372853+00:00
-- url     : https://prove2.me/submissions/afa02ef3-287a-4298-863b-0a9354ecded7

import Mathlib
import Definitions.hex_ac.hex_79.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenAmple
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_cf.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointOfTrivialO1Pullback
import Theorems.hex_02.hex_45.Thm_GlobalTheory_BdDim_exists_basicOpen_eq_nonzeroLocus
import Theorems.hex_6c.hex_28.Thm_GlobalTheory_BdDim_isIso_appTop_of_isProper
import Theorems.hex_ea.hex_56.Thm_GlobalTheory_BdDim_exists_factor_of_isIso_appTop
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_f0.hex_d7.Thm_GlobalTheory_ProjCone_isAffineOpen_chart
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_59.hex_e3.Thm_GlobalTheory_WeightGen_exists_mem_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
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
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BdDim
namespace GlobalTheory.BdDim
theorem _root_.solution : ∀ (o k₀ : Type) [CommRing o] [Field k₀] [IsAlgClosed k₀] (b : o →+* k₀) (W : Scheme.{0}) (s : W ⟶ Sp k₀) (n : ℕ) (f : W ⟶ PSpace o n), IsIntegral W → IsProper s → f ≫ PSpace.str o n = s ≫ spMap b → LBIso ((ProjSpace.O1 o n).pull f) (LB.triv W) → ∃ y : Sp k₀ ⟶ PSpace o n, s ≫ y = f := by
  intro o k₀ _ _ _ b W s n f _ _ _ h
  have hF : IsField Γ(W, ⊤) := isField_of_universallyClosed k₀ s
  obtain ⟨x⟩ : Nonempty W := inferInstance
  obtain ⟨i, hi⟩ := ProjSpace.exists_mem_chart o n (f x)
  obtain ⟨g, hg⟩ := exists_basicOpen_eq_nonzeroLocus (LB.isLB_pull (ProjSpace.O1_isLB o n) f) h
    (Cartier.secPull (ProjSpace.coord o n i) f)
  rw [Cartier.nonzeroLocus_secPull, ProjSpace.nonzeroLocus_coord] at hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [Scheme.basicOpen_zero] at hg
    exact hg.ge (show x ∈ f ⁻¹ᵁ (ProjSpace.O1 o n).U i from hi)
  have hu : IsUnit g := (hF.mul_inv_cancel hg0).elim fun c hc => IsUnit.of_mul_eq_one c hc
  rw [W.basicOpen_of_isUnit hu] at hg
  have hr : Set.range f ⊆ Set.range (ProjSpace.chart o n i).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨c, rfl⟩
    exact hg.le (Set.mem_univ c)
  have : IsAffine (ProjSpace.chart o n i) := ProjSpace.isAffineOpen_chart o n i
  have := isIso_appTop_of_isProper s
  obtain ⟨y, hy⟩ := exists_factor_of_isIso_appTop s (IsOpenImmersion.lift (ProjSpace.chart o n i).ι f hr)
  exact ⟨y ≫ (ProjSpace.chart o n i).ι, by rw [reassoc_of% hy, IsOpenImmersion.lift_fac]⟩
end GlobalTheory.BdDim
