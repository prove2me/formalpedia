-- Prove2me | Theorems.hex_1c.hex_c8.Thm_Ideal_nonempty_algEquiv_localization_atPrime_comap_quotientMk_of_mem_minimalPrimes
-- name    : Ideal.nonempty_algEquiv_localization_atPrime_comap_quotientMk_of_mem_minimalPrimes
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:17.329972+00:00
-- url     : https://prove2.me/theorems/1cc8ffe9-b938-5f9d-8a1f-8b4a4936c735
-- title:
--   Local rings of a quotient by a minimal prime
-- statement:
--   Let $B$ be an $R$-algebra whose localizations at maximal ideals are domains, $\mathfrak p$ a minimal prime and $Q'$ a prime of $B/\mathfrak p$ with preimage $Q$ in $B$. Then $B_Q\cong(B/\mathfrak p)_{Q'}$ as $R$-algebras.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Proposition 9.14 (tag 00CT), p. 18. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 25.1 (tag 00EU), p. 49. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem Ideal.nonempty_algEquiv_localization_atPrime_comap_quotientMk_of_mem_minimalPrimes
    (R : Type*) [CommRing R] {B : Type*} [CommRing B] [Algebra R B]
    (hB : ∀ (Q : Ideal B) [Q.IsMaximal], IsDomain (Localization.AtPrime Q))
    {p : Ideal B} (hp : p ∈ minimalPrimes B) (Q' : Ideal (B ⧸ p)) [Q'.IsPrime] :
    Nonempty (Localization.AtPrime (Q'.comap (Ideal.Quotient.mk p)) ≃ₐ[R]
      Localization.AtPrime Q') := by sorry
