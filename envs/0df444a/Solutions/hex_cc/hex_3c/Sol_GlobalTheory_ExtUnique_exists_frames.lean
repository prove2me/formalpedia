-- Prove2me | solution 1 for GlobalTheory.ExtUnique.exists_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:25:52.66889+00:00
-- url     : https://prove2.me/submissions/9164925a-d0aa-44a6-9cd7-86c1fa2a95d7

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_1c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyGtCoordOfIsGt
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_54.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianIsoOfExtensionIso
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
import Theorems.hex_5f.hex_8a.Thm_GlobalTheory_LevelExpansion_act_q
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_5a.hex_11.Thm_GlobalTheory_SiegelDescent_one_comp
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_1a.hex_38.Thm_GlobalTheory_WeightGen_act_q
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_c7.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_act_q
import Theorems.hex_12.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_finite
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] SplitExt.free SplitExt.finite
open GlobalTheory GlobalTheory.ExtUnique
variable {S : Scheme.{0}} {G G' B : Over S}
open WeightGen
namespace GlobalTheory.ExtUnique
theorem _root_.solution {E : SplitExt S} [GrpObj G] (d : E.GtDatum G) (β : E.B ≅ B) {κ : Type} (b : Module.Basis κ ℤ E.X)
    (N : κ → LB B.left) (h : ∀ k, HasGen (d.q ≫ β.hom).left (act d).left (snd (splitTorus S E.X) G).left (N k)
      (wt E.X G (b k))) : ∃ s : Frames N (d.q ≫ β.hom), IsFrames s ∧ IsTorsor d.i b s := by
  choose s s₁ s₂ using h
  have := d.q_hom
  have := d.i_hom
  have e₁ : ∀ {Z : Over S} (t : Z ⟶ splitTorus S E.X) (g : Z ⟶ G), lift t g ≫ act d = (t ≫ d.i) * g := fun t g => by
    rw [Hom.mul_def, comp_lift_assoc, lift_fst_assoc, lift_snd]
  refine ⟨s, s₁, fun t g => ?_, fun {Z} g₁ g₂ e => ?_, MonObj.one_comp _, fun t g k W r w j hj => ?_⟩
  · rw [← e₁, Category.assoc, ← Category.assoc (act d), act_q, Category.assoc, lift_snd_assoc]
  · have e' : g₁ ≫ d.q = g₂ ≫ d.q := by
      rw [← cancel_mono β.hom, Category.assoc, Category.assoc, e]
    have w : (g₁ * g₂⁻¹) ≫ d.q = toUnit Z ≫ η[E.B] := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, e', mul_inv_cancel]
      rfl
    exact ⟨d.isKernel.lift _ _ w, by rw [d.isKernel.lift_fst, inv_mul_cancel_right]⟩
  · have E₁ : (lift t g).left ≫ (act d).left = ((t ≫ d.i) * g).left := by rw [← Over.comp_left, e₁]
    have E₂ : (lift t g).left ≫ (snd (splitTorus S E.X) G).left = g.left := by rw [← Over.comp_left, lift_snd]
    have E₃ : (lift t g).left ≫ (fst (splitTorus S E.X) G).left = t.left := by rw [← Over.comp_left, lift_fst]
    have h₁ : (snd (splitTorus S E.X) G).left ((r ≫ (lift t g).left) w) = g.left (r w) :=
      congrArg (fun f => f (r w)) E₂
    have := s₂ k W (r ≫ (lift t g).left) w j (by rw [h₁]; exact hj)
    rwa [wt, Category.assoc, Category.assoc, Category.assoc, E₁, E₂, E₃] at this
end GlobalTheory.ExtUnique
