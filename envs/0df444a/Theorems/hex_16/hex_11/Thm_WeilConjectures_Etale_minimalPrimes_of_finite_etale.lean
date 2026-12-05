-- Prove2me | Theorems.hex_16.hex_11.Thm_WeilConjectures_Etale_minimalPrimes_of_finite_etale
-- name    : WeilConjectures.Etale.minimalPrimes_of_finite_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:59.70842+00:00
-- url     : https://prove2.me/theorems/16114899-6f29-5360-8b4b-74eb63da179c
-- title:
--   Minimal primes of a finite étale algebra over a normal domain
-- statement:
--   Let $S$ be a noetherian integrally closed domain and $D$ finite étale over $S$. Then $D$ is reduced with finitely many minimal primes, distinct minimal primes are comaximal, and each minimal prime is $(1-e)$ for an idempotent $e$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 163.9 (tag 033C), p. 454. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 37.16 (tag 030C), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false

theorem WeilConjectures.Etale.minimalPrimes_of_finite_etale (S D : Type) [CommRing S] [IsDomain S]
    [IsIntegrallyClosed S] [IsNoetherianRing S] [CommRing D] [Algebra S D] [Module.Finite S D]
    [Algebra.Etale S D] :
    (minimalPrimes D).Finite ∧ IsReduced D ∧
      (∀ q ∈ minimalPrimes D, ∀ q' ∈ minimalPrimes D, q ≠ q' → q ⊔ q' = ⊤) ∧
      ∀ q ∈ minimalPrimes D, ∃ e : D, IsIdempotentElem e ∧ q = Ideal.span {1 - e} := by sorry
