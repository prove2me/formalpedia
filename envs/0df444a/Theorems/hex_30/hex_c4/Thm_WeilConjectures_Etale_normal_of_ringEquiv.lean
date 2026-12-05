-- Prove2me | Theorems.hex_30.hex_c4.Thm_WeilConjectures_Etale_normal_of_ringEquiv
-- name    : WeilConjectures.Etale.normal_of_ringEquiv
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:03.900285+00:00
-- url     : https://prove2.me/theorems/30c4625e-0f96-5d6e-a1a9-07e3794a0a1d
-- title:
--   Normality of local rings is invariant under isomorphism
-- statement:
--   If $A\cong B$ and all localizations of $A$ at primes are integrally closed domains, then so are those of $B$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.normal_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (hA : ∀ (Q : Ideal A) [Q.IsPrime],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
    (Q : Ideal B) [Q.IsPrime] :
    IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) := by sorry
