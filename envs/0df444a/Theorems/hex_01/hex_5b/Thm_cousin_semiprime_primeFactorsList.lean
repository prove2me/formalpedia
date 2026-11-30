-- Prove2me | Theorems.hex_01.hex_5b.Thm_cousin_semiprime_primeFactorsList
-- name    : cousin_semiprime_primeFactorsList
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T21:55:58.406928+00:00
-- url     : https://prove2.me/theorems/015bf201-27fd-4db8-bdfe-4b59846d7d4a
-- title:
--   The prime factor list of a cousin semiprime
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \exists\, p,\ \ p \text{ prime} \ \land\ p+4 \text{ prime} \ \land\ n = p(p+4) \ \land\ \mathrm{primeFactorsList}(n) = [p,\ p+4].$$
--
--   The canonical sorted prime factorization of a cousin semiprime is exactly its
--   two primes in increasing order:
--   $$\texttt{primeFactorsList}\ 21 = [3, 7], \quad [7, 11] \text{ for } 77, \quad [13, 17] \text{ for } 221, \quad [19, 23] \text{ for } 437 .$$
--
--   **Formalization.** A one-line reduction: transport via `gap_semiprime_four_iff`
--   (imported) and apply `gap_semiprime_primeFactorsList` at $k = 4$ (with `by
--   norm_num` discharging $4 \neq 0$).
--
--   **Reuse.** A reduction through `gap_semiprime_primeFactorsList`. List-level
--   companion of `cousin_semiprime_divisors`.
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_b1.hex_c5.Thm_gap_semiprime_primeFactorsList

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_b1.hex_c5.Thm_gap_semiprime_primeFactorsList

theorem cousin_semiprime_primeFactorsList (n : ℕ) (h : IsCousinSemiprime n) :
    ∃ p, p.Prime ∧ (p + 4).Prime ∧ n = p * (p + 4) ∧
      n.primeFactorsList = [p, p + 4] := by
  sorry
