-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusPic.exists_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:46:21.857513+00:00
-- url     : https://prove2.me/submissions/09452eb8-fa09-4d97-ac99-e4bcb7256159

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_ab.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqSingleOfIsUnitCoeff
import Definitions.hex_3f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsDescendThrough
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGroupQuotientPullback
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_7f.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PicardClassTrivialBySeesaw
import Theorems.hex_65.hex_a5.Thm_GlobalTheory_CompanionTheory_TorusPic_exists_unit_ratio
import Theorems.hex_8b.hex_0e.Thm_GlobalTheory_CompanionTheory_TorusPic_lift_act
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_05.hex_da.Thm_GlobalTheory_CompanionTheory_TorusMono_torus_unit_eq_char_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a7.hex_13.Thm_GlobalTheory_UU_BiTrivUniq_exists_unit_ratio
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5f.hex_b5.Thm_GlobalTheory_WeilExp_val_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CechPic
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusPic
open GlobalTheory.UU GlobalTheory.UU.PackageDescent
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G Y : Over S} [GrpObj G]
variable [Module.Free ℤ X] {X' : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.TorusPic
theorem _root_.solution [ConnectedSpace (G ⊗ Y).left] [IsReduced (G ⊗ Y).left]
    (i : splitTorus S X ⟶ G) [IsMonHom i] (P : (G ⊗ Y).left ⟶ X')
    (hP : (act i Y).left ≫ P = (snd (splitTorus S X) (G ⊗ Y)).left ≫ P)
    {N : LB X'} (hN : N.IsLB) (u : LB.Gen (N.pull P)) (hu : u.IsGen) :
    ∃ χ : X, ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (g : Z ⟶ G) (y : Z ⟶ Y) (z : Z.left) (J), Good N z J →
      val u (lift ((t ≫ i) * g) y).left z J = gm (𝟙 Z.left) z ⊤ (chV t χ) * val u (lift g y).left z J := by
  obtain ⟨v, hv⟩ := exists_unit_ratio hN (φ := fun _ : PUnit => (act i Y).left ≫ P)
    (φ' := fun _ => (snd (splitTorus S X) (G ⊗ Y)).left ≫ P) (funext fun _ => hP) (ε := fun _ => 1)
    (LB.pullGen N _ _ u (act i Y).left) (DVR.pullGen_isGen _ _ _ _ hu _)
    (LB.pullGen N _ _ u (snd (splitTorus S X) (G ⊗ Y)).left) (DVR.pullGen_isGen _ _ _ _ hu _)
  obtain ⟨χ, hχ⟩ := GlobalTheory.CompanionTheory.TorusMono.torus_unit_eq_char_mul S X (G ⊗ Y) v
  refine ⟨χ, fun Z t g y z J hJ => ?_⟩
  have key : ∀ t' : Z ⟶ splitTorus S X, val u (lift ((t' ≫ i) * g) y).left z J =
      gm (lift t' (lift g y)).left z ⊤ v * val u (lift g y).left z J := by
    intro t'
    have h := hv Z.left (lift t' (lift g y)).left z J hJ
    rw [val_pull hJ, val_pull hJ, ← Over.comp_left, ← Over.comp_left, lift_act, lift_snd] at h
    exact h
  have h1 : gm (lift (1 : Z ⟶ splitTorus S X) (lift g y)).left z ⊤ v = 1 := by
    have h := key 1
    rw [MonObj.one_comp, _root_.one_mul] at h
    exact mul_eq_right.1 h.symm
  have h2 : Units.map (lift t (lift g y)).left.appTop.hom.toMonoidHom v = chV t χ *
      Units.map (lift (1 : Z ⟶ splitTorus S X) (lift g y)).left.appTop.hom.toMonoidHom v :=
    Units.ext (hχ Z t (lift g y))
  rw [key t, gm_top _ z v, h2, map_mul, ← gm_top, h1, _root_.mul_one]
end GlobalTheory.CompanionTheory.TorusPic
