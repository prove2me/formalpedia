-- Prove2me | Theorems.hex_04.hex_68.Thm_Ideal_faithfulSMul_quotient_of_mem_minimalPrimes_of_isTorsionFree
-- name    : Ideal.faithfulSMul_quotient_of_mem_minimalPrimes_of_isTorsionFree
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:14.072651+00:00
-- url     : https://prove2.me/theorems/0468cfe6-69cf-5cd9-8161-7df628d13039
-- title:
--   Torsion-freeness passes to quotients by minimal primes
-- statement:
--   Let $R$ be a domain and $B$ a torsion-free $R$-algebra. For every minimal prime $\mathfrak p$ of $B$, $R$ acts faithfully on $B/\mathfrak p$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem Ideal.faithfulSMul_quotient_of_mem_minimalPrimes_of_isTorsionFree
    (R B : Type*) [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
    [Module.IsTorsionFree R B] {p : Ideal B} (hp : p ∈ minimalPrimes B) :
    FaithfulSMul R (B ⧸ p) := by sorry
