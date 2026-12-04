-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusPic.exists_unit_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:37:28.311418+00:00
-- url     : https://prove2.me/submissions/8aa96226-c840-4631-a37a-2dbf468de41b

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_ab.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqSingleOfIsUnitCoeff
import Definitions.hex_3f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsDescendThrough
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGroupQuotientPullback
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_7f.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PicardClassTrivialBySeesaw
import Theorems.hex_65.hex_a5.Thm_GlobalTheory_CompanionTheory_TorusPic_exists_unit_ratio
import Theorems.hex_c3.hex_51.Thm_GlobalTheory_CompanionTheory_TorusPic_comp_sec
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_Cartier_IsRegularFn_mul_right_cancel
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a7.hex_13.Thm_GlobalTheory_UU_BiTrivUniq_exists_unit_ratio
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
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
theorem _root_.solution {B : Over S} (i : splitTorus S X ⟶ G) (q : G ⟶ B)
    (hiq : ∀ {Z : Over S} (t : Z ⟶ splitTorus S X) (g : Z ⟶ G), ((t ≫ i) * g) ≫ q = g ≫ q)
    (P : (G ⊗ Y).left ⟶ X') (E : B.left ⟶ X') (y₀ : 𝟙_ (Over S) ⟶ Y)
    (hE : (sec G y₀).left ≫ P = q.left ≫ E)
    {N : LB X'} (hN : N.IsLB) (u : LB.Gen (N.pull P)) (hu : u.IsGen) (s : LB.Gen (N.pull E)) (hs : s.IsGen)
    (χ : X) (hw : ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (g : Z ⟶ G) (y : Z ⟶ Y) (z : Z.left) (J), Good N z J →
      val u (lift ((t ≫ i) * g) y).left z J = gm (𝟙 Z.left) z ⊤ (chV t χ) * val u (lift g y).left z J) :
    ∃ f : Γ(G.left, ⊤)ˣ, ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (g : Z ⟶ G) (z : Z.left),
      gm ((t ≫ i) * g).left z ⊤ f = gm (𝟙 Z.left) z ⊤ (chV t χ) * gm g.left z ⊤ f := by
  obtain ⟨f, hf⟩ := exists_unit_ratio hN (φ := fun _ : PUnit => (sec G y₀).left ≫ P)
    (φ' := fun _ => q.left ≫ E) (funext fun _ => hE) (ε := fun _ => 1)
    (LB.pullGen N _ _ u (sec G y₀).left) (DVR.pullGen_isGen _ _ _ _ hu _)
    (LB.pullGen N _ _ s q.left) (DVR.pullGen_isGen _ _ _ _ hs _)
  refine ⟨f, fun Z t g z => ?_⟩
  obtain ⟨J, hJ⟩ := exists_good_pt hN z
  have a := hf Z.left ((t ≫ i) * g).left z J hJ
  have b := hf Z.left g.left z J hJ
  rw [val_pull hJ, val_pull hJ, ← Over.comp_left, ← Over.comp_left, comp_sec, hiq] at a
  rw [val_pull hJ, val_pull hJ, ← Over.comp_left, ← Over.comp_left, comp_sec] at b
  have c := hw Z t g (toUnit Z ≫ y₀) z J hJ
  rw [a, b, ← _root_.mul_assoc] at c
  exact mul_right_cancel c
end GlobalTheory.CompanionTheory.TorusPic
