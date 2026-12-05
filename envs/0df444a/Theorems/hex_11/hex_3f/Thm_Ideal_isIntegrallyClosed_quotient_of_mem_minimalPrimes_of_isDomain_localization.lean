-- Prove2me | Theorems.hex_11.hex_3f.Thm_Ideal_isIntegrallyClosed_quotient_of_mem_minimalPrimes_of_isDomain_localization
-- name    : Ideal.isIntegrallyClosed_quotient_of_mem_minimalPrimes_of_isDomain_localization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:16.303637+00:00
-- url     : https://prove2.me/theorems/113f00f7-8a65-5e1b-a337-8eb6997b4921
-- title:
--   Quotients by minimal primes of a normal ring are integrally closed
-- statement:
--   If all localizations of $B$ at maximal ideals are integrally closed domains, then $B/\mathfrak p$ is integrally closed for every minimal prime $\mathfrak p$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemmas 37.10 (tag 030B) and 37.16 (tag 030C), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem Ideal.isIntegrallyClosed_quotient_of_mem_minimalPrimes_of_isDomain_localization
    (B : Type*) [CommRing B]
    (hB : ∀ (Q : Ideal B) [Q.IsMaximal],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
    (p : Ideal B) [p.IsPrime] (hp : p ∈ minimalPrimes B) :
    IsIntegrallyClosed (B ⧸ p) := by sorry
