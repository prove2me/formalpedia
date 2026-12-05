-- Prove2me | solution 1 for Polynomial.localizationAtPrime_isDomain_local_normal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:43:59.937966+00:00
-- url     : https://prove2.me/submissions/82abaa65-3e2f-473d-ad7f-ec2297410c82

import Mathlib
import Theorems.hex_02.hex_eb.Thm_Polynomial_isDomain_and_isIntegrallyClosed_of_base

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.localizationAtPrime_isDomain_local_normal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

/-- Local rings of $R[t]$ are normal domains -/
theorem _root_.solution
    (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (p : Ideal (Polynomial R)) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsLocalRing (Localization.AtPrime p) ∧
      IsIntegrallyClosed (Localization.AtPrime p) := by
  obtain ⟨polynomialDomain, polynomialNormal⟩ :=
    Polynomial.isDomain_and_isIntegrallyClosed_of_base R
  letI domainPolynomials : IsDomain (Polynomial R) := polynomialDomain
  letI normalPolynomials : IsIntegrallyClosed (Polynomial R) := polynomialNormal
  exact ⟨inferInstance, inferInstance,
    isIntegrallyClosed_of_isLocalization (Localization.AtPrime p)
      p.primeCompl p.primeCompl_le_nonZeroDivisors⟩

end
