-- Prove2me | Theorems.hex_08.hex_69.Thm_gap_semiprime_divisors
-- name    : gap_semiprime_divisors
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:13:19.136137+00:00
-- url     : https://prove2.me/theorems/08695295-8dd0-5063-844b-180512b7cc33
-- title:
--   The divisors of a gap semiprime
-- statement:
--   For every $k, n \in \mathbb{N}$ with $k \neq 0$,
--   $$\mathrm{IsGapSemiprime}(k, n) \;\Longrightarrow\; \exists\, p,\ \ p \text{ prime} \ \land\ p+k \text{ prime} \ \land\ n = p(p+k) \ \land\ \{d : d \mid n\} = \{1,\, p,\, p+k,\, n\}.$$
--
--   For $k \neq 0$ the two primes $p$ and $p+k$ are distinct, so $n = p(p+k)$ is a
--   product of two *distinct* primes and its divisor lattice is exactly
--   $$1 \;<\; \{p,\ p+k\} \;<\; n,$$
--   i.e. four divisors: $1$, $p$, $p+k$ and $n$. (For $k = 0$ the set would be
--   $\{1, p, p^2\}$ — only three elements — which is why the hypothesis
--   $k \neq 0$ appears here and in the divisor-level targets below.) Concretely,
--   $15$ has divisors $\{1, 3, 5, 15\}$ and $21$ has $\{1, 3, 7, 21\}$.
--
--   **Formalization.** Unpack to $n = p(p+k)$; rewrite `Nat.divisors_mul` and the
--   two `Nat.Prime.divisors` to identify $n.\mathrm{divisors}$ with the product
--   $\{1,p\} \times \{1, p+k\}$; then `ext x` and split both inclusions: forward,
--   `Finset.mem_mul` plus a four-way `rcases` on membership in the two pairs with
--   `simp`; backward, an explicit `Finset.mem_mul.mpr` witness for each of the four
--   elements $\{1, p, p+k, n\}$.
--
--   **Reuse.** Direct — no imports beyond the definitions. The $k = 4$ instance is
--   `cousin_semiprime_divisors`, which also drives `cousin_semiprime_divisors_card`
--   ($\tau(n) = 4$) and underlies `gap_semiprime_sum_divisors` and
--   `gap_semiprime_totient`.
-- source:
--   Original result; elementary consequence of the platform definitions `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa) and `IsEdenicSemiprime` (p2m:definition/94d96afa-0c8a-5e9f-a2f0-b0cc98d5b1e2). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Semiprime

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

theorem gap_semiprime_divisors (k n : ℕ) (hk : k ≠ 0) (h : IsGapSemiprime k n) :
    ∃ p, p.Prime ∧ (p + k).Prime ∧ n = p * (p + k) ∧
      n.divisors = {1, p, p + k, n} := by
  sorry
