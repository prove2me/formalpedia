-- Prove2me | Theorems.hex_02.hex_f1.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_inv_app_quotient
-- name    : WeilConjectures.Etale.DerivedPushCocycle.mapHomotopyCategoryPlusCompIso_inv_app_quotient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:16.025076+00:00
-- url     : https://prove2.me/theorems/02f1054b-98f4-5a3e-9177-558f371b78dd
-- title:
--   The inverse composition isomorphism of functors on $K^+$ is computed termwise
-- statement:
--   Inverse form of `mapHomotopyCategoryPlusCompIso_hom_app_quotient`.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60. Termwise computation on bounded below complexes. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]

theorem WeilConjectures.Etale.DerivedPushCocycle.mapHomotopyCategoryPlusCompIso_inv_app_quotient
    {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} [F.Additive] [G.Additive] [H.Additive]
    (e : F ⋙ G ≅ H) (L : CochainComplex.Plus A) :
    (Functor.mapHomotopyCategoryPlusCompIso e).inv.app ((HomotopyCategory.Plus.quotient A).obj L) =
      (HomotopyCategory.Plus.quotient C).map
        (X := H.mapCochainComplexPlus.obj L)
        (Y := G.mapCochainComplexPlus.obj (F.mapCochainComplexPlus.obj L)) (ObjectProperty.homMk
          ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).inv.app L.obj)) := by sorry
