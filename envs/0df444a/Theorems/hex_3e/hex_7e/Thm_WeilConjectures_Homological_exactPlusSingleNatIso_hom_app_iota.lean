-- Prove2me | Theorems.hex_3e.hex_7e.Thm_WeilConjectures_Homological_exactPlusSingleNatIso_hom_app_iota
-- name    : WeilConjectures.Homological.exactPlusSingleNatIso_hom_app_iota
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:19:02.658828+00:00
-- url     : https://prove2.me/theorems/3e7ebf78-7053-52ba-afed-1b52b7948366
-- title:
--   Two identifications $F^+(X[0])\cong(FX)[0]$ agree
-- statement:
--   For an exact functor $F$ and an object $X$, the identification $F^+(X[0])\cong(FX)[0]$ in $D^+$ (`exactPlusSingleNatIso`), viewed in $D$, is the identification $D(F)(X[0])\cong(FX)[0]$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

open WeilConjectures WeilConjectures.TraceFormula
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso)
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {Y : C} (R : InjectiveResolution Y) (R' : InjectiveResolution (F.obj Y))
  (ψ : (F.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : F.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)
omit R R' ψ

theorem WeilConjectures.Homological.exactPlusSingleNatIso_hom_app_iota (X : C) :
    DerivedCategory.Plus.ι.map ((exactPlusSingleNatIso F 0).hom.app X) =
      (F.mapDerivedCategorySingleFunctor 0).hom.app X := by sorry
