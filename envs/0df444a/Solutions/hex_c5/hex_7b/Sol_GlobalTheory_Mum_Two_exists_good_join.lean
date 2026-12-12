-- Prove2me | solution 1 for GlobalTheory.Mum.Two.exists_good_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:07:59.446027+00:00
-- url     : https://prove2.me/submissions/3d67b669-3b13-4eaf-bad4-2916234a8e7e

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_74.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenOfIso
import Theorems.hex_cb.hex_74.Thm_GlobalTheory_Mum_Two_nonempty_idx
import Theorems.hex_4f.hex_ab.Thm_GlobalTheory_Mum_Two_join_isLB
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_1e.hex_d4.Thm_GlobalTheory_DoubledPoint_inl_ne_inr
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_66.hex_ae.Thm_GlobalTheory_LabelsAgree_exists_good
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_86.hex_18.Thm_GlobalTheory_TorusConst_exists_good
import Theorems.hex_01.hex_d4.Thm_GlobalTheory_ZH_CrdIso_rr
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_ZM_RepBC_rr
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Two
variable {X₁ X₂ Z : Scheme.{0}}
variable (M₁ : LB X₁) (M₂ : LB X₂)
variable {M₁ M₂}
namespace GlobalTheory.Mum.Two
theorem _root_.solution (h₁ : M₁.IsLB) (h₂ : M₂.IsLB) [Nonempty X₁] [Nonempty X₂] {z : Z} {J₁ : (Z ⟶ X₁) → M₁.ι}
    {J₂ : (Z ⟶ X₂) → M₂.ι} (g₁ : Good M₁ z J₁) (g₂ : Good M₂ z J₂) :
    ∃ J, Good (join M₁ M₂) z J ∧ rl J = J₁ ∧ rr J = J₂ := by
  obtain ⟨i₀⟩ := nonempty_idx h₁
  obtain ⟨j₀⟩ := nonempty_idx h₂
  obtain ⟨J, hJ, e⟩ := exists_good (join M₁ M₂) (join_isLB h₁ h₂) z (K := (Z ⟶ X₁) ⊕ (Z ⟶ X₂))
    (Sum.elim (· ≫ coprod.inl) (· ≫ coprod.inr)) (Sum.elim (fun ψ => (J₁ ψ, j₀)) (fun ψ => (i₀, J₂ ψ))) (by
      rintro (a | a) (b | b) e
      · obtain rfl : a = b := (cancel_mono (coprod.inl : X₁ ⟶ X₁ ⨿ X₂)).1 e
        rfl
      · exact (inl_ne_inr (a z) (b z) (congrArg (fun q : Z ⟶ X₁ ⨿ X₂ => q z) e)).elim
      · exact (inl_ne_inr (b z) (a z) (congrArg (fun q : Z ⟶ X₁ ⨿ X₂ => q z) e).symm).elim
      · obtain rfl : a = b := (cancel_mono (coprod.inr : X₂ ⟶ X₁ ⨿ X₂)).1 e
        rfl) (by
      rintro (a | a)
      · exact (mem_jU_inl _ _ _).2 (g₁ a)
      · exact (mem_jU_inr _ _ _).2 (g₂ a))
  exact ⟨J, hJ, funext fun ψ => congrArg Prod.fst (e (.inl ψ)), funext fun ψ => congrArg Prod.snd (e (.inr ψ))⟩
end GlobalTheory.Mum.Two
