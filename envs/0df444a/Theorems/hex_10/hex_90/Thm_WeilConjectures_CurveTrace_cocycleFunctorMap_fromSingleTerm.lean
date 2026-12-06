-- Prove2me | Theorems.hex_10.hex_90.Thm_WeilConjectures_CurveTrace_cocycleFunctorMap_fromSingleTerm
-- name    : WeilConjectures.CurveTrace.cocycleFunctorMap_fromSingleTerm
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:32:58.559671+00:00
-- url     : https://prove2.me/theorems/10901ccc-a4b2-493f-afc0-1f5f07db0156
-- title:
--   The image of a cocycle from a complex in degree 0 under an additive functor, read on the degree-0 term
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an additive functor between abelian categories, $A\in\mathcal C$, $K$ a cochain complex and $z$ a cocycle of degree $q$ from $A[0]$ to $K$. The cochain $F(z)$ (`cocycleFunctorMap`) precomposed with $F(A)[0]\cong F(A[0])$ corresponds, as a map $F(A)\to F(K)^q$, to $F$ applied to the map $A\to K^q$ corresponding to $z$ (`Cochain.fromSingleEquiv`).
-- source:
--   Auxiliary lemma of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_66.hex_91.Def_WeilConjectures_CurveTrace_CocycleFunctorMap

open WeilConjectures
open WeilConjectures.CurveTrace
open CategoryTheory HomologicalComplex CochainComplex HomComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] {A : C} {K : CochainComplex C ℤ} {q : ℤ}
  (z : Cocycle ((singleFunctor C 0).obj A) K q)

theorem WeilConjectures.CurveTrace.cocycleFunctorMap_fromSingleTerm :
    Cochain.fromSingleEquiv (zero_add q)
        (((cocycleFunctorMap F z).precomp
          ((singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app A)).1) =
      F.map (Cochain.fromSingleEquiv (zero_add q) z.1) := by sorry
