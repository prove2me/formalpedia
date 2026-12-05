-- Prove2me | Theorems.hex_01.hex_ec.Thm_WeilConjectures_Homological_exactPlusSingleNatIso_shift
-- name    : WeilConjectures.Homological.exactPlusSingleNatIso_shift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:19:04.095631+00:00
-- url     : https://prove2.me/theorems/01ec9677-199e-5304-8c14-5ff7ca135ec4
-- title:
--   $\varphi^+(X[-a])\cong(\varphi X)[-a]$ commutes with shifts
-- statement:
--   For an exact $\varphi$, $n+a=a'$ and $X$, the identifications $\varphi^+(X[-a])\cong(\varphi X)[-a]$ and $\varphi^+(X[-a'])\cong(\varphi X)[-a']$ are compatible with $X[-a]\cong(X[-a'])[n]$ and the commutation of $\varphi^+$ with shifts.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (2.2.6) and (2.2.6.1), p. 45 ($G\circ RF$ is a right derived functor of $GF$ when $G$ is exact), and (2.1.1), pp. 38–39. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso)
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

theorem WeilConjectures.Homological.exactPlusSingleNatIso_shift (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ]
    [PreservesFiniteColimits φ] (n a a' : ℤ) (h : n + a = a') (X : A) :
    (pullPlus φ).map (((DerivedCategory.Plus.singleFunctors A).shiftIso n a a' h).hom.app X) ≫
        (exactPlusSingleNatIso φ a).hom.app X =
      ((pullPlus φ).commShiftIso n).hom.app ((DerivedCategory.Plus.singleFunctor A a').obj X) ≫
        ((exactPlusSingleNatIso φ a').hom.app X)⟦n⟧' ≫
        ((DerivedCategory.Plus.singleFunctors B).shiftIso n a a' h).hom.app (φ.obj X) := by sorry
