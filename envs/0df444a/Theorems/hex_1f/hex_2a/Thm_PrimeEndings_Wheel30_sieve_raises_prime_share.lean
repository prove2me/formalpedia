-- Prove2me | Theorems.hex_1f.hex_2a.Thm_PrimeEndings_Wheel30_sieve_raises_prime_share
-- name    : PrimeEndings.Wheel30.sieve_raises_prime_share
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T09:52:02.419002+00:00
-- url     : https://prove2.me/theorems/1f2a727a-f345-5e4c-99f1-aa455214d43a
-- title:
--   The wheel-30 sieve strictly raises the share of primes
-- statement:
--   Let $m \ge 1$ and $N = 30m$. Write $\pi(N)$ for the number of primes below $N$, $S(N)$ for the number of survivors of the wheel-30 sieve below $N$, and $\pi_S(N)$ for the number of primes below $N$ that survive. Then
--
--   $$\frac{\pi(N)}{N} < \frac{\pi_S(N)}{S(N)}.$$
--
--   That is, a number drawn uniformly from the survivors below $N$ is strictly more likely to be prime than a number drawn uniformly from all of $0, \dots, N-1$. The sieve removes $22/30$ of all numbers but only the primes $2, 3, 5$. The restriction to multiples of $30$ matters: below $5$ the only survivor is $1$, which is not prime.
--
--   **Formalization Note.** `survives` is `PrimeEndings.Wheel30.survives` from `Def_PrimeEndings_Wheel30`: last decimal digit $1,3,7$ or $9$ and not a multiple of $3$. `Nat.count p n` counts the $k < n$ with $p(k)$.
-- source:
--   OEIS A007775, Numbers not divisible by 2, 3 or 5 (density 4/15, a(n+8) = a(n) + 30): https://oeis.org/A007775 ; wheel-30 sieve of the prime-endings study, https://github.com/mfala22ss/prime-endings

import Definitions.hex_2e.hex_5a.Def_PrimeEndings_Wheel30
import Mathlib

open PrimeEndings.Wheel30

namespace PrimeEndings.Wheel30
theorem sieve_raises_prime_share (m : ℕ) (hm : 1 ≤ m) :
    (Nat.count Nat.Prime (30 * m) : ℚ) / (30 * m) <
      (Nat.count (fun x ↦ x.Prime ∧ survives x) (30 * m) : ℚ) /
        (Nat.count survives (30 * m)) := by sorry
end PrimeEndings.Wheel30
