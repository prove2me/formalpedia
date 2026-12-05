-- Prove2me | Theorems.hex_31.hex_71.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_assoc
-- name    : WeilConjectures.Etale.DerivedPushCocycle.rightDerivedCompositionNatIso_assoc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:20.093247+00:00
-- url     : https://prove2.me/theorems/317124d8-6346-5397-ae46-a49073c15d83
-- title:
--   Associativity of the composition isomorphisms of right derived functors
-- statement:
--   For additive $F$, $G$, $H$ between abelian categories with enough injectives, $F$ and $G$ preserving injectives, the two decompositions of $R(HGF)$ as $RH\circ RG\circ RF$ by the composition isomorphisms agree.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$ and diagram (3.6.4.1), p. 110, and (3.6.5), p. 111; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.22.1 (tag 015M), p. 74. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_61.Def_WeilConjectures_PoincareDuality_TraceFKDerivedComposeNat

open WeilConjectures WeilConjectures.PoincareDuality
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.PoincareDuality.TraceFK
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
variable [EnoughInjectives A] [EnoughInjectives B]

theorem WeilConjectures.Etale.DerivedPushCocycle.rightDerivedCompositionNatIso_assoc [EnoughInjectives C] (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D)
    [F.Additive] [G.Additive] [H.Additive] [F.PreservesInjectiveObjects]
    [G.PreservesInjectiveObjects] [(F ⋙ G).PreservesInjectiveObjects] :
    (rightDerivedCompositionNatIso (F ⋙ G) H).hom ≫
        Functor.whiskerRight (rightDerivedCompositionNatIso F G).hom H.rightDerivedFunctorPlus ≫
          (Functor.associator _ _ _).hom =
      (rightDerivedCompositionNatIso F (G ⋙ H)).hom ≫
        Functor.whiskerLeft F.rightDerivedFunctorPlus (rightDerivedCompositionNatIso G H).hom := by sorry
