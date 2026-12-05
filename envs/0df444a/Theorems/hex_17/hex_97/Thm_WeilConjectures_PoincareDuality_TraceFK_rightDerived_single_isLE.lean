-- Prove2me | Theorems.hex_17.hex_97.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerived_single_isLE
-- name    : WeilConjectures.PoincareDuality.TraceFK.rightDerived_single_isLE
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:40.748149+00:00
-- url     : https://prove2.me/theorems/1797e2ea-325f-513f-a62e-74b27cdb2fe3
-- title:
--   Amplitude of derived functors on shifted objects
-- statement:
--   If $RF(X[0])$ is concentrated in degrees $\le d$, then $RF(X[-i])$ is concentrated in degrees $\le i+d$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian DerivedCategory
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive]
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.rightDerived_single_isLE (X : A) (d : ℤ)
    (h : (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X)).IsLE d)
    (i : ℤ) :
    (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A i).obj X)).IsLE (i + d) := by sorry
