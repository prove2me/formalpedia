-- Prove2me | Theorems.hex_05.hex_f8.Thm_ZetaMap_lastDigit_primes_infinite
-- name    : ZetaMap.lastDigit_primes_infinite
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:41:56.317504+00:00
-- url     : https://prove2.me/theorems/05f80264-f269-54ec-8ef2-8b9b0a2bb4e7
-- title:
--   Infinitely many primes in each last digit
-- statement:
--   For $a$ coprime to $10$, the set of primes $p$ with $p\bmod10=a\bmod10$ is infinite.
-- source:
--   mfala22ss, The decimal sieve through the zeta function (note, 2026); general versions in Mathlib (Mathlib/NumberTheory/LSeries, EulerProduct, DirichletCharacter); Mathlib `Nat.infinite_setOfPred_prime_and_modEq` (Dirichlet's theorem)

import Mathlib

open Complex DirichletCharacter ArithmeticFunction

namespace ZetaMap
theorem lastDigit_primes_infinite {a : ℕ} (ha : a.Coprime 10) :
    {p : ℕ | p.Prime ∧ p % 10 = a % 10}.Infinite := by sorry
end ZetaMap
