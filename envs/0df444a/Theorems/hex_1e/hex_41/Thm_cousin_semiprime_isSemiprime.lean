-- Prove2me | Theorems.hex_1e.hex_41.Thm_cousin_semiprime_isSemiprime
-- name    : cousin_semiprime_isSemiprime
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T21:55:52.677886+00:00
-- url     : https://prove2.me/theorems/1e415b59-5830-41e6-9ed8-2b556d71169e
-- title:
--   Every cousin semiprime is a semiprime
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \mathrm{IsSemiprime}(n),$$
--   i.e. $n = p(p+4)$ is a product of two primes counted with multiplicity
--   ($\Omega(n) = 2$).
--
--   This is `gap_semiprime_semiprime` at $k = 4$. Examples: $\Omega(21) = \Omega(77)
--   = \Omega(221) = \Omega(437) = 2$. It is the soundness statement that the
--   cousin family is contained in the semiprimes, and it is what makes
--   `semiprimeCounting` count these objects.
--
--   **Formalization.** A one-line reduction: transport via `gap_semiprime_four_iff`
--   (imported) and apply `gap_semiprime_semiprime` at $k = 4$.
--
--   **Reuse.** A reduction through `gap_semiprime_semiprime`. The counting side is
--   `semiprimeCounting_even` / `semiprimeCounting_monotone`.
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_a9.hex_1b.Thm_gap_semiprime_semiprime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_a9.hex_1b.Thm_gap_semiprime_semiprime

theorem cousin_semiprime_isSemiprime (n : ℕ) (h : IsCousinSemiprime n) :
    Nat.IsSemiprime n := by
  sorry
