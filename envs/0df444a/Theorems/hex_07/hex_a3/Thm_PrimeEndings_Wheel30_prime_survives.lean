-- Prove2me | Theorems.hex_07.hex_a3.Thm_PrimeEndings_Wheel30_prime_survives
-- name    : PrimeEndings.Wheel30.prime_survives
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T09:52:03.988261+00:00
-- url     : https://prove2.me/theorems/07a3b3a7-5835-5eab-b5b6-c676ae395ea5
-- title:
--   Every prime above 5 survives the wheel-30 sieve
-- statement:
--   Let $p$ be a prime with $p > 5$. Then $p$ survives the wheel-30 sieve: its last decimal digit is $1$, $3$, $7$ or $9$, and $3 \nmid p$.
--
--   So discarding every number that ends in $0,2,4,5,6,8$ or is a multiple of $3$ never discards a prime above $5$; the only primes removed are $2$, $3$ and $5$.
--
--   **Formalization Note.** `survives` is `PrimeEndings.Wheel30.survives` from `Def_PrimeEndings_Wheel30`: last decimal digit $1,3,7$ or $9$ and not a multiple of $3$. `Nat.count p n` counts the $k < n$ with $p(k)$.
-- source:
--   OEIS A007775, Numbers not divisible by 2, 3 or 5 (density 4/15, a(n+8) = a(n) + 30): https://oeis.org/A007775 ; wheel-30 sieve of the prime-endings study, https://github.com/mfala22ss/prime-endings

import Definitions.hex_2e.hex_5a.Def_PrimeEndings_Wheel30
import Mathlib

open PrimeEndings.Wheel30

namespace PrimeEndings.Wheel30
theorem prime_survives (p : ℕ) (hp : p.Prime) (h5 : 5 < p) : survives p := by sorry
end PrimeEndings.Wheel30
