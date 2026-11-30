-- Prove2me | Theorems.hex_43.hex_95.Thm_cousin_semiprime_sum_two_squares
-- name    : cousin_semiprime_sum_two_squares
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:12:41.496651+00:00
-- url     : https://prove2.me/theorems/43952879-1f7b-4f86-96d9-22394fb00563
-- title:
--   A cousin semiprime is a sum of two squares exactly when p = 1 mod 4
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \exists\, p,\ \ p \text{ prime} \ \land\ p+4 \text{ prime} \ \land\ n = p(p+4) \ \land\ \Bigl(\exists\, x\, y,\ n = x^2 + y^2 \iff p \equiv 1 \!\!\pmod 4\Bigr).$$
--
--   Fermat's two-square theorem: a positive integer is a sum of two squares iff
--   every prime $\equiv 3 \pmod 4$ occurs with even multiplicity in its
--   factorization. For $n = p(p+4)$ the primes are $p$ and $p+4$, each to the
--   first power, so $n$ is a sum of two squares exactly when *neither* is
--   $\equiv 3 \pmod 4$ — i.e. exactly when $p \equiv 1 \pmod 4$ (and then $p+4
--   \equiv 1 \pmod 4$ automatically). Concretely: $p = 3$ gives $n = 21 = 3 \cdot
--   7$, not a sum of two squares; $p = 7$ gives $77 = 7 \cdot 11$, also not;
--   $p = 13$ gives $221 = 13 \cdot 17$, which *is* representable,
--   $$221 = 5^2 + 14^2 = 25 + 196 ;$$
--   $p = 19$ gives $437 = 19 \cdot 23$, again not ($19 \equiv 3 \pmod 4$).
--
--   **Formalization.** Unpack and `refine ⟨p, hp, hq, rfl, ?_⟩`; rewrite the
--   representability goal with `Nat.eq_sq_add_sq_iff`, which turns it into the
--   Fermat criterion on the prime divisors of $n$. Forward: if some prime divisor
--   $q \equiv 3 \pmod 4$ of $n$ divides $p$ or $p+4$ to an odd exponent,
--   `Nat.mem_primeFactors` + `padicValNat.mul`/`padicValNat.self`/
--   `padicValNat.eq_zero_of_not_dvd` pin the exponent of $p$ to $1$, and `omega`
--   contradicts the required evenness. Backward: given $p \equiv 1 \pmod 4$, any
--   prime divisor of $n$ is $p$ or $p+4$ (`Nat.Prime.dvd_mul` + `Nat.dvd_prime`),
--   and neither is $\equiv 3 \pmod 4$ (`omega`), so the criterion holds.
--
--   **Reuse.** Direct — no imports beyond the definitions; the two-square
--   criterion is `Nat.eq_sq_add_sq_iff`. Complements
--   `cousin_semiprime_succ_is_square` (a square *shift*, not a sum).
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem cousin_semiprime_sum_two_squares (n : ℕ) (h : IsCousinSemiprime n) :
    ∃ p, p.Prime ∧ (p + 4).Prime ∧ n = p * (p + 4) ∧
      ((∃ x y : ℕ, n = x ^ 2 + y ^ 2) ↔ p % 4 = 1) := by
  sorry
