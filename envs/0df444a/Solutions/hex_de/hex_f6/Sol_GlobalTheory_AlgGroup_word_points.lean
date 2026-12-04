-- Prove2me | solution 1 for GlobalTheory.AlgGroup.word_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:47:21.723748+00:00
-- url     : https://prove2.me/submissions/0715385f-f76d-42f7-a16e-a74a733dc7f8

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfIsProjBy
import Definitions.hex_5f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsIsoOfIsClosedImmersionOfThickeningsOfIsProper
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_73.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKernelVector
import Definitions.hex_91.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomEqOfThickeningPoints
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyPerfectSectionsComplexOfSmoothProj
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_9c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAbelianSchemeOfAbelianThickenings
import Theorems.hex_4c.hex_f7.Thm_GlobalTheory_AlgGroup_comp_word
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.AlgGroup
open GlobalTheory.AbLaw GlobalTheory.AbLaw.Seesaw
variable {R : Type} [CommRing R] {I : Ideal R}
  {Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} {B : Over (Spec (CommRingCat.of R))}
  {b : ∀ e, (Y e).left ⟶ B.left}
namespace GlobalTheory.AlgGroup
theorem _root_.solution {κ : Type} {S S₁ : Scheme.{0}} {B Z : Over S} {G₁ T₁ : Over S₁} [GrpObj G₁] {f : S₁ ⟶ S}
    {b₁ : G₁.left ⟶ B.left} (hb : IsPullback b₁ G₁.hom B.hom f) {π : T₁.left ⟶ Z.left}
    (hπ : IsPullback π T₁.hom Z.hom f) (p : κ → (Z ⟶ B)) (X : κ → (T₁ ⟶ G₁))
    (hX : ∀ i, π ≫ (p i).left = (X i).left ≫ b₁) (w : FreeGroup κ) (g : Z ⟶ B)
    (hg : π ≫ g.left = (FreeGroup.lift X w).left ≫ b₁) (T : Over S₁) (k : Over.mk (T.hom ≫ f) ⟶ Z)
    (x : κ → (T ⟶ G₁)) (hx : ∀ i, (k ≫ p i).left = (x i).left ≫ b₁) :
    (k ≫ g).left = (FreeGroup.lift x w).left ≫ b₁ := by
  let k' : T ⟶ T₁ := Over.homMk (hπ.lift k.left T.hom (Over.w k)) (hπ.lift_snd _ _ _)
  have hk : k'.left ≫ π = k.left := hπ.lift_fst _ _ _
  have h₁ : ∀ i, k' ≫ X i = x i := fun i => by
    refine Over.OverMorphism.ext (hb.hom_ext ?_ ?_)
    · rw [Over.comp_left, Category.assoc, ← hX, ← Category.assoc, hk, ← hx, Over.comp_left]
    · rw [Over.w, Over.w]
  rw [← comp_word k' _ _ h₁, Over.comp_left, ← hk, Category.assoc, Category.assoc, hg]
end GlobalTheory.AlgGroup
