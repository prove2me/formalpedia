-- Prove2me | Theorems.hex_2c.hex_51.Thm_WeilConjectures_Homological_rightDerivedExchange_fac_app
-- name    : WeilConjectures.Homological.rightDerivedExchange_fac_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:38:51.756256+00:00
-- url     : https://prove2.me/theorems/2c514b5a-c72d-5037-a5c9-9865cfd12cfa
-- title:
--   The exchange of right derived functors read through the units
-- statement:
--   For an isomorphism $\varepsilon:FG\cong F'G'$ of composites of additive functors and $N\in K^+$, the derived units of $F$, $G$, $F'$, $G'$ intertwine the exchange of the right derived functors with the termwise exchange.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

variable {A B B' C : Type*} [Category* A] [Category* B] [Category* B'] [Category* C]
  [Abelian A] [Abelian B] [Abelian B'] [Abelian C]
  {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C}
  [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory B']
  [HasDerivedCategory C] [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives B']
  [F.PreservesInjectiveObjects] [F'.PreservesInjectiveObjects]

theorem WeilConjectures.Homological.rightDerivedExchange_fac_app (ε : F ⋙ G ≅ F' ⋙ G') (N : HomotopyCategory.Plus A) :
    G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj N) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app N) ≫
          (rightDerivedExchange ε).hom.app (DerivedCategory.Plus.Qh.obj N) =
      DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusExchange ε).app N) ≫
        G'.rightDerivedFunctorPlusUnit.app (F'.mapHomotopyCategoryPlus.obj N) ≫
          G'.rightDerivedFunctorPlus.map (F'.rightDerivedFunctorPlusUnit.app N) := by sorry
