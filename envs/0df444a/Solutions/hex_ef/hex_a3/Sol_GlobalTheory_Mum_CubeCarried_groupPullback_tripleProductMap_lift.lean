-- Prove2me | solution 1 for GlobalTheory.Mum.CubeCarried.groupPullback_tripleProductMap_lift
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:35:10.554315+00:00
-- url     : https://prove2.me/submissions/c339c343-08e9-4fe8-9790-685a975e9a36

import Mathlib
import Definitions.hex_bc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarriedOver
import Definitions.hex_44.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarried
import Definitions.hex_c8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorOfTheoremOfCubeTenPoints
import Definitions.hex_3c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackPointsLiftMulInv
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupPullbackTripleProductMapLift
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_e7.hex_a9.Thm_GlobalTheory_NormalCubeExt_groupPullback_tripleProductMap_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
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
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.CubeCarried
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]

theorem solution (m : CubeMap G G) {T T' : Over S} (h : T'.left ⟶ T.left) (x' y' z' : T' ⟶ G) (x y z : T ⟶ G)
    (hx : x'.left ≫ m.F = h ≫ x.left) (hy : y'.left ≫ m.F = h ≫ y.left) (hz : z'.left ≫ m.F = h ≫ z.left) :
    (lift x' (lift y' z')).left ≫ m.F3 = h ≫ (lift x (lift y z)).left := by
  have hps : ∀ i : Fin 3, ReciprocityTheory.ChartRestriction.G.Semi.psum G
      (ReciprocityTheory.ChartRestriction.G.Semi.x3 G) {i} = ReciprocityTheory.ChartRestriction.G.Semi.x3 G i := by
    intro i
    unfold ReciprocityTheory.ChartRestriction.G.Semi.psum
    have hl : (List.finRange 3).filter (· ∈ ({i} : Finset (Fin 3))) = [i] := by
      fin_cases i <;> decide
    rw [hl, List.foldr_cons, List.foldr_nil]
    unfold ReciprocityTheory.ChartRestriction.G.Semi.padd ReciprocityTheory.ChartRestriction.G.Semi.pzero
    exact MonObj.lift_comp_one_right _ _
  have hc : ∀ i : Fin 3, (ReciprocityTheory.ChartRestriction.G.Semi.x3 G i).left ≫ m.F =
      m.F3 ≫ (ReciprocityTheory.ChartRestriction.G.Semi.x3 G i).left := by
    intro i
    have h1 := m.psum_comm {i}
    rwa [hps] at h1
  have k0 : ∀ {W : Over S} (a b c : W ⟶ G), (CartesianMonoidalCategory.lift a (CartesianMonoidalCategory.lift b c)).left ≫
      (ReciprocityTheory.ChartRestriction.G.Semi.x3 G 0).left = a.left := by
    intro W a b c
    rw [← Over.comp_left]
    show (CartesianMonoidalCategory.lift a (CartesianMonoidalCategory.lift b c) ≫ CartesianMonoidalCategory.fst _ _).left = a.left
    rw [CartesianMonoidalCategory.lift_fst]
  have k1 : ∀ {W : Over S} (a b c : W ⟶ G), (CartesianMonoidalCategory.lift a (CartesianMonoidalCategory.lift b c)).left ≫
      (ReciprocityTheory.ChartRestriction.G.Semi.x3 G 1).left = b.left := by
    intro W a b c
    rw [← Over.comp_left]
    show (CartesianMonoidalCategory.lift a (CartesianMonoidalCategory.lift b c) ≫
      CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _).left = b.left
    rw [CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_fst]
  have k2 : ∀ {W : Over S} (a b c : W ⟶ G), (CartesianMonoidalCategory.lift a (CartesianMonoidalCategory.lift b c)).left ≫
      (ReciprocityTheory.ChartRestriction.G.Semi.x3 G 2).left = c.left := by
    intro W a b c
    rw [← Over.comp_left]
    show (CartesianMonoidalCategory.lift a (CartesianMonoidalCategory.lift b c) ≫
      CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _).left = c.left
    rw [CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd]
  have key : ∀ (f₁ f₂ : T'.left ⟶ (ReciprocityTheory.ChartRestriction.G.Semi.G3 G).left),
      f₁ ≫ (ReciprocityTheory.ChartRestriction.G.Semi.x3 G 0).left = f₂ ≫ (ReciprocityTheory.ChartRestriction.G.Semi.x3 G 0).left →
      f₁ ≫ (ReciprocityTheory.ChartRestriction.G.Semi.x3 G 1).left = f₂ ≫ (ReciprocityTheory.ChartRestriction.G.Semi.x3 G 1).left →
      f₁ ≫ (ReciprocityTheory.ChartRestriction.G.Semi.x3 G 2).left = f₂ ≫ (ReciprocityTheory.ChartRestriction.G.Semi.x3 G 2).left →
      f₁ = f₂ := by
    intro f₁ f₂ e0 e1 e2
    refine Over.tensorObj_ext _ _ e0 ?_
    refine Over.tensorObj_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc]
      exact e1
    · rw [Category.assoc, Category.assoc]
      exact e2
  apply key
  · rw [Category.assoc, ← hc 0, ← Category.assoc, Category.assoc h, k0, k0]
    exact hx
  · rw [Category.assoc, ← hc 1, ← Category.assoc, Category.assoc h, k1, k1]
    exact hy
  · rw [Category.assoc, ← hc 2, ← Category.assoc, Category.assoc h, k2, k2]
    exact hz
