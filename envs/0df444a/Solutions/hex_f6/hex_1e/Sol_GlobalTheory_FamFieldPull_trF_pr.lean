-- Prove2me | solution 1 for GlobalTheory.FamFieldPull.trF_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:46:30.457021+00:00
-- url     : https://prove2.me/submissions/b16b65c3-6500-49a2-b310-8075b3ca7b1d

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Theorems.hex_2b.hex_6d.Thm_GlobalTheory_FamFieldPull_shift_pr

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FamFieldPull
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') (F : Type) [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable (hT : (TF (R := R') F).hom ≫ specOf φ = (TF (R := R) F).hom)
  {Θ : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left}
  (h₁ : Θ ≫ (fst (TF (R := R) F) D.P.A).left = (fst (TF (R := R') F) D'.P.A).left)
  (h₂ : Θ ≫ (DegPre.prB D F).left = (DegPre.prB D' F).left ≫ prA hD)
include hT h₁ h₂
namespace GlobalTheory.FamFieldPull
theorem _root_.solution (mu : D'.X) : (DegPre.trF D' F mu).left ≫ Θ = Θ ≫ (DegPre.trF D F (hD.xe mu)).left := by
  have a₁ : (DegPre.trF D' F mu).left ≫ (fst (TF (R := R') F) D'.P.A).left = (fst (TF (R := R') F) D'.P.A).left :=
    congrArg (fun q => q.left) (lift_fst _ _ : DegPre.trF D' F mu ≫ _ = _)
  have a₂ : (DegPre.trF D F (hD.xe mu)).left ≫ (fst (TF (R := R) F) D.P.A).left = (fst (TF (R := R) F) D.P.A).left :=
    congrArg (fun q => q.left) (lift_fst _ _ : DegPre.trF D F (hD.xe mu) ≫ _ = _)
  have b₁ : (DegPre.trF D' F mu).left ≫ (DegPre.prB D' F).left = (DegPre.prB D' F * cP D' _ mu).left :=
    congrArg (fun q => q.left) (lift_snd _ _ : DegPre.trF D' F mu ≫ _ = _)
  have b₂ : (DegPre.trF D F (hD.xe mu)).left ≫ (DegPre.prB D F).left = (DegPre.prB D F * cP D _ (hD.xe mu)).left :=
    congrArg (fun q => q.left) (lift_snd _ _ : DegPre.trF D F (hD.xe mu) ≫ _ = _)
  apply pullback.hom_ext
  · show (_ ≫ Θ) ≫ (fst (TF (R := R) F) D.P.A).left = (Θ ≫ _) ≫ (fst (TF (R := R) F) D.P.A).left
    rw [Category.assoc, Category.assoc, h₁, a₁, a₂, h₁]
  · show (_ ≫ Θ) ≫ (DegPre.prB D F).left = (Θ ≫ _) ≫ (DegPre.prB D F).left
    rw [Category.assoc, Category.assoc, h₂, b₂, ← Category.assoc, b₁]
    exact shift_pr hD F hT h₁ h₂ mu
end GlobalTheory.FamFieldPull
