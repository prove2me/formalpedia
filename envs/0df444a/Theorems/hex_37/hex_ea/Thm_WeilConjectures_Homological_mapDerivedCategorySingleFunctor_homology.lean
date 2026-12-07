-- Prove2me | Theorems.hex_37.hex_ea.Thm_WeilConjectures_Homological_mapDerivedCategorySingleFunctor_homology
-- name    : WeilConjectures.Homological.mapDerivedCategorySingleFunctor_homology
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:18:57.160907+00:00
-- url     : https://prove2.me/theorems/37ea636a-2960-5862-bb45-07996a31a734
-- title:
--   $H^n$ of $D(\varphi)(M[-n])\cong(\varphi M)[-n]$
-- statement:
--   For exact $\varphi$, $n$ and $M$: $H^n$ of $D(\varphi)(M[-n])\cong(\varphi M)[-n]$ followed by $H^n((\varphi M)[-n])\cong\varphi M$ equals $H^nD(\varphi)\cong\varphi H^n$ at $M[-n]$ followed by $\varphi(H^n(M[-n])\cong M)$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open private WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]
local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso

theorem WeilConjectures.Homological.mapDerivedCategorySingleFunctor_homology (n : ℤ) (M : A) :
    (DerivedCategory.homologyFunctor B n).map ((φ.mapDerivedCategorySingleFunctor n).hom.app M) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso B n).hom.app (φ.obj M) =
      (dHN φ n).hom.app ((DerivedCategory.singleFunctor A n).obj M) ≫
        φ.map ((DerivedCategory.singleFunctorCompHomologyFunctorIso A n).hom.app M) := by sorry
