-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_G_H1_CanonicalLiftTraces_comp_fam__bbc83dc1c24a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:34.438203+00:00
-- url     : https://prove2.me/submissions/704f65f6-f556-4601-a604-6b27cef4c2a6

import Definitions.hex_4d.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_CanonicalLiftEigen
import Definitions.hex_08.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_CanonicalLiftTraces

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftTraces
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
  {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X]
namespace ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftTraces
theorem _root_.solution {T : Over (Spec (CommRingCat.of V))} (X : T ⟶ DegPre.BF D.toPre F) (ξ : D.toPre.X) (i : Fin 4) :
    X.left ≫ DegPre.famφ D.toPre F ξ i =
      (![X ≫ DegPre.prB D.toPre F, (X ≫ DegPre.prB D.toPre F) * cP D.toPre T ξ, cP D.toPre T ξ, 1] i).left := by
  fin_cases i
  · simp [DegPre.famφ]
  · show X.left ≫ (DegPre.prB D.toPre F * (toUnit _ ≫ D.toPre.c ξ)).left =
      ((X ≫ DegPre.prB D.toPre F) * cP D.toPre T ξ).left
    rw [← Over.comp_left, comp_mul, ← Category.assoc, comp_toUnit]
    rfl
  · show X.left ≫ (toUnit _ ≫ D.toPre.c ξ).left = (cP D.toPre T ξ).left
    rw [← Over.comp_left, ← Category.assoc, comp_toUnit]
    rfl
  · show X.left ≫ (toUnit _ ≫ η[D.toPre.P.A]).left = (1 : T ⟶ D.toPre.P.A).left
    rw [← Over.comp_left, ← Hom.one_def, comp_one]
end ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftTraces
