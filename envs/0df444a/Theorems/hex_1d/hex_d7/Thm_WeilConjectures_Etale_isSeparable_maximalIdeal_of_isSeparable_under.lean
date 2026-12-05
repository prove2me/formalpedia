-- Prove2me | Theorems.hex_1d.hex_d7.Thm_WeilConjectures_Etale_isSeparable_maximalIdeal_of_isSeparable_under
-- name    : WeilConjectures.Etale.isSeparable_maximalIdeal_of_isSeparable_under
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:45.858117+00:00
-- url     : https://prove2.me/theorems/1dd71392-7b72-5a1b-9928-bf3837bcd68e
-- title:
--   Separability of residue fields at a localized prime
-- statement:
--   Let $A$ be local, $\mathfrak m$ a prime of an $A$-algebra $B_A$ over the maximal ideal of $A$, with $A\to(B_A)_{\mathfrak m}$ local. If $\kappa(\mathfrak m)$ is separable over the residue field of $A$, so is the residue field of $(B_A)_{\mathfrak m}$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open IsLocalRing

theorem WeilConjectures.Etale.isSeparable_maximalIdeal_of_isSeparable_under
    {A BA : Type*} [CommRing A] [IsLocalRing A] [CommRing BA] [Algebra A BA]
    (m : Ideal BA) [m.IsPrime] (hm : m.under A = maximalIdeal A)
    [IsLocalHom (algebraMap A (Localization.AtPrime m))]
    (hsep : letI := Localization.AtPrime.algebraOfLiesOver (m.under A) m
      Algebra.IsSeparable (m.under A).ResidueField m.ResidueField) :
    letI := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A)
      (maximalIdeal (Localization.AtPrime m))
    Algebra.IsSeparable (maximalIdeal A).ResidueField
      (maximalIdeal (Localization.AtPrime m)).ResidueField := by sorry
