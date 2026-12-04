-- Prove2me | Theorems.hex_0b.hex_e2.Thm_LefebvreLemmas_nt_choose_two_mul_prime_modEq_two
-- name    : LefebvreLemmas.nt_choose_two_mul_prime_modEq_two
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:48:32.838824+00:00
-- url     : https://prove2.me/theorems/0be204c3-3e1a-52df-97d0-0989b875e2f5
-- title:
--   Choose two mul prime modeq two
-- statement:
--   For every prime $p$, $\binom{2p}{p} \equiv 2 \pmod{p^2}$; equivalently $\binom{2p-1}{p-1} \equiv 1 \pmod{p^2}$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   C. Babbage, Demonstration of a theorem relating to prime numbers, Edinburgh Philosophical Journal 1 (1819), 46-49 (stated there as binom(2p-1, p-1) = 1 mod p^2 for odd primes; equivalent form)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Babbage's congruence.** For every prime `p`, `C(2p, p) ≡ 2 (mod p²)`; equivalently `C(2p - 1, p - 1) ≡ 1 (mod p²)`. -/
theorem nt_choose_two_mul_prime_modEq_two (p : ℕ) (hp : p.Prime) : (2 * p).choose p ≡ 2 [MOD p ^ 2] := by
  sorry

end LefebvreLemmas
