-- Prove2me | Theorems.hex_16.hex_13.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_naturality_right
-- name    : WeilConjectures.Etale.DerivedPushCocycle.rightDerivedCompositionNatIso_naturality_right
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:24:32.440005+00:00
-- url     : https://prove2.me/theorems/1613c970-bb0c-5af8-a3b3-b9b158b252c0
-- title:
--   Naturality of the composition isomorphism of right derived functors in the second functor
-- statement:
--   For $F$ preserving injectives and $b:G\cong G'$, $R(F\circ b)$ followed by $R(G'F)\cong RG'\circ RF$ equals $R(GF)\cong RG\circ RF$ followed by $R(b)\circ RF$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$ and diagram (3.6.4.1), p. 110, and (3.6.5), p. 111; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.22.1 (tag 015M), p. 74. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat

open WeilConjectures WeilConjectures.Etale WeilConjectures.PoincareDuality
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.PoincareDuality.TraceFK
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
variable [EnoughInjectives A] [EnoughInjectives B]

@[reassoc]

theorem WeilConjectures.Etale.DerivedPushCocycle.rightDerivedCompositionNatIso_naturality_right (F : A ⥤ B) {G G' : B ⥤ C}
    [F.Additive] [G.Additive] [G'.Additive] [F.PreservesInjectiveObjects] (b : G ≅ G') :
    (rightDerivedOfNatIso (Functor.isoWhiskerLeft F b)).hom ≫
        (rightDerivedCompositionNatIso F G').hom =
      (rightDerivedCompositionNatIso F G).hom ≫
        Functor.whiskerLeft F.rightDerivedFunctorPlus (rightDerivedOfNatIso b).hom := by sorry
