-- Prove2me | Theorems.hex_0d.hex_76.Thm_WeilConjectures_CurveTrace_exactFunctorSingleFactor_hom
-- name    : WeilConjectures.CurveTrace.exactFunctorSingleFactor_hom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:32:48.640357+00:00
-- url     : https://prove2.me/theorems/0d769fb8-2b8a-4b27-8210-b0b106b0616a
-- title:
--   The derived functor of an exact functor on objects in degree 0, written through the factorization isomorphisms
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an exact additive functor between abelian categories with derived categories. For $Y\in\mathcal C$, the component at $Y$ of Mathlib's isomorphism $D(F)(Y[0])\cong F(Y)[0]$ (`mapDerivedCategorySingleFunctor 0`) equals the composite of: $D(F)$ applied to $Y[0]\cong Q(Y[0])$, the factorization $D(F)\circ Q\cong Q\circ K(F)$ at the complex $Y[0]$, $Q$ applied to $K(F)(Y[0])\cong F(Y)[0]$, and the inverse of $F(Y)[0]\cong Q(F(Y)[0])$.
-- source:
--   Auxiliary lemma of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem WeilConjectures.CurveTrace.exactFunctorSingleFactor_hom (Y : C) :
    (F.mapDerivedCategorySingleFunctor 0).hom.app Y =
      F.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app Y) ≫
        F.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor C 0).obj Y) ≫
        DerivedCategory.Q.map ((F.mapCochainComplexSingleFunctor 0).hom.app Y) ≫
        (DerivedCategory.singleFunctorIsoCompQ D 0).inv.app (F.obj Y) := by sorry
