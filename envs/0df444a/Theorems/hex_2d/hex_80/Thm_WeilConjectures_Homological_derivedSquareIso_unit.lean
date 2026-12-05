-- Prove2me | Theorems.hex_2d.hex_80.Thm_WeilConjectures_Homological_derivedSquareIso_unit
-- name    : WeilConjectures.Homological.derivedSquareIso_unit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:28:32.945601+00:00
-- url     : https://prove2.me/theorems/2d80a141-609c-57ac-8c48-5f0d30dcae42
-- title:
--   Derived squares of mates and the units of derived adjunctions
-- statement:
--   For adjunctions $a_1$, $a_2$ of exact functors, exact $G$, $H$ and $\beta$ the mate of $\alpha$, $D(G)$ of the derived unit of $a_1$ followed by `derivedSquareIso β` equals the derived unit of $a_2$ followed by $D(R_2)$ of `derivedSquareIso α`.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.10), p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c1.hex_12.Def_WeilConjectures_Homological_DerivedSquareIso
import Definitions.hex_30.hex_5a.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactAdj

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.PoincareDuality.TraceFK (exactDerivedAdjunction)
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits R₁] [PreservesFiniteColimits R₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [PreservesFiniteLimits R₂] [PreservesFiniteColimits R₂]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)

theorem WeilConjectures.Homological.derivedSquareIso_unit (α : G ⋙ L₂ ≅ L₁ ⋙ H) (β : R₁ ⋙ G ≅ H ⋙ R₂)
    (hβ : mateEquiv a₁ a₂ α.hom = β.hom) (c : DerivedCategory A) :
    G.mapDerivedCategory.map ((exactDerivedAdjunction a₁).unit.app c) ≫
        (derivedSquareIso β).hom.app (L₁.mapDerivedCategory.obj c) =
      (exactDerivedAdjunction a₂).unit.app (G.mapDerivedCategory.obj c) ≫
        R₂.mapDerivedCategory.map ((derivedSquareIso α).hom.app c) := by sorry
