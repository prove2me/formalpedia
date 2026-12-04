-- Prove2me | solution 1 for GlobalTheory.GrpAlg.exists_group_operations_of_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:05:02.53199+00:00
-- url     : https://prove2.me/submissions/78f84ab3-2e11-4bd6-9db2-488cab438928

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAlgebraizationGroupOperationsCdvr
import Theorems.hex_ba.hex_2c.Thm_GlobalTheory_GrpAlg_inv_one_of_isGrpPullback
import Theorems.hex_95.hex_98.Thm_GlobalTheory_GrpAlg_exists_operation_of_extend
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GrpAlg
namespace GlobalTheory.GrpAlg
theorem _root_.solution {S : Scheme.{0}} {R : ℕ → Scheme.{0}} (s : ∀ e, R e ⟶ S)
    (r : ∀ e, R e ⟶ R (e + 1)) (Y : ∀ e, Over (R e)) [∀ e, GrpObj (Y e)]
    (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left) (hβ : ∀ e, IsGrpPullback (Y e) (Y (e + 1)) (r e) (β e))
    (B : Over S) (b : ∀ e, (Y e).left ⟶ B.left) (hb : ∀ e, IsPullback (b e) (Y e).hom B.hom (s e))
    (hβb : ∀ e, β e ≫ b (e + 1) = b e)
    (Z : Over S → ∀ e, Over (R e)) (w : ∀ W e, (Z W e).left ⟶ W.left)
    (hw : ∀ W e, IsPullback (w W e) (Z W e).hom W.hom (s e))
    (ζ : ∀ W e, (Z W e).left ⟶ (Z W (e + 1)).left)
    (hζ : ∀ W e, ζ W e ≫ (Z W (e + 1)).hom = (Z W e).hom ≫ r e)
    (hζw : ∀ W e, ζ W e ≫ w W (e + 1) = w W e) (P : Over S → Prop)
    (ext : ∀ W, P W → ∀ f : ∀ e, (Z W e).left ⟶ B.left, (∀ e, f e ≫ B.hom = w W e ≫ W.hom) →
      (∀ e, ζ W e ≫ f (e + 1) = f e) → ∃ g : W ⟶ B, ∀ e, w W e ≫ g.left = f e)
    (h₂ : P (B ⊗ B)) (h₁ : P B) (h₀ : P (𝟙_ _)) :
    ∃ (mu : B ⊗ B ⟶ B) (io : B ⟶ B) (un : 𝟙_ _ ⟶ B), (∀ e (T : Over (R e)) (x y : T ⟶ Y e) (x₀ y₀ : Over.mk (T.hom ≫ s e) ⟶ B), x₀.left = x.left ≫ b e → y₀.left = y.left ≫ b e → (lift x₀ y₀ ≫ mu).left = (x * y).left ≫ b e ∧ (x₀ ≫ io).left = (x⁻¹).left ≫ b e ∧ (toUnit (Over.mk (T.hom ≫ s e)) ≫ un).left = (1 : T ⟶ Y e).left ≫ b e) := by
  have key := fun W hW => exists_operation_of_extend s r Y β (fun e => (hβ e).1.w) B b hb hβb W (Z W) (w W)
    (hw W) (ζ W) (hζ W) (hζw W) (ext W hW)
  obtain ⟨mu, hmu⟩ := key _ h₂ Bool (fun i => cond i (fst B B) (snd B B))
    (fun _ _ x => x true * x false) (fun _ _ _ t x => comp_mul _ _ _)
    (fun e T x x₀ h => (hβ e).2 T _ _ _ _ (h true) (h false))
  obtain ⟨io, hio⟩ := key _ h₁ Unit (fun _ => 𝟙 B) (fun _ _ x => (x ())⁻¹)
    (fun _ _ _ t x => GrpObj.comp_inv _ _)
    (fun e T x x₀ h => (inv_one_of_isGrpPullback (hβ e) T).1 _ _ (h ()))
  obtain ⟨un, hun⟩ := key _ h₀ Empty Empty.elim (fun _ _ _ => 1) (fun _ _ _ t x => comp_one _)
    (fun e T x x₀ h => (inv_one_of_isGrpPullback (hβ e) T).2)
  refine ⟨mu, io, un, fun e T x y x₀ y₀ hx hy => ⟨?_, ?_, ?_⟩⟩
  · refine hmu e T (fun i => cond i x y) _ fun i => ?_
    cases i
    · exact (congrArg (·.left) (lift_snd x₀ y₀)).trans hy
    · exact (congrArg (·.left) (lift_fst x₀ y₀)).trans hx
  · exact hio e T (fun _ => x) _ fun _ => (congrArg (·.left) (Category.comp_id x₀)).trans hx
  · exact hun e T Empty.elim _ fun i => i.elim
end GlobalTheory.GrpAlg
