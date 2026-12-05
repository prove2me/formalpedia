-- Prove2me | solution 1 for WeilConjectures.Etale.etale_quotient_minimalPrime
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:48:57.728046+00:00
-- url     : https://prove2.me/submissions/aedf1471-8e34-48a1-85be-f1b4202ede0f

import Mathlib
import Theorems.hex_16.hex_11.Thm_WeilConjectures_Etale_minimalPrimes_of_finite_etale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etale_quotient_minimalPrime`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace WeilConjectures.Etale

/-- Quotients of a finite étale algebra by minimal primes are finite étale -/
theorem _root_.solution (S D : Type) [CommRing S] [IsDomain S]
    [IsIntegrallyClosed S] [IsNoetherianRing S] [CommRing D] [Algebra S D] [Module.Finite S D]
    [Algebra.Etale S D] (q : Ideal D) (hq : q ∈ minimalPrimes D) :
    Algebra.Etale S (D ⧸ q) ∧ Module.Finite S (D ⧸ q) := by
  obtain ⟨-, -, -, hid⟩ := minimalPrimes_of_finite_etale S D
  obtain ⟨e, he, hqe⟩ := hid q hq
  haveI : IsLocalization.Away e (D ⧸ q) :=
    IsLocalization.away_of_isIdempotentElem he
      (by rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker, hqe])
      Ideal.Quotient.mk_surjective
  haveI : Algebra.Etale D (D ⧸ q) := Algebra.Etale.of_isLocalizationAway e
  exact ⟨Algebra.Etale.comp S D (D ⧸ q), inferInstance⟩

end WeilConjectures.Etale
end

end
