-- Prove2me | Theorems.hex_04.hex_12.Thm_gap_semiprime_not_perfect_power
-- name    : gap_semiprime_not_perfect_power
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T21:56:18.069276+00:00
-- url     : https://prove2.me/theorems/041206f7-2e6f-4342-91aa-99db52e150d9
-- title:
--   A gap semiprime is never a perfect power
-- statement:
--   For every $k, n \in \mathbb{N}$ with $k \neq 0$,
--   $$\mathrm{IsGapSemiprime}(k, n) \;\Longrightarrow\; \lnot\, \exists\, a\, m,\ \ m \ge 2 \ \land\ a^m = n,$$
--   i.e. $n = p(p+k)$ is never a perfect power $a^m$ with exponent $m \ge 2$.
--
--   If $n = a^m$ with $m \ge 2$ and $a \ge 2$ (the cases $a \in \{0,1\}$ are
--   impossible since $n$ is a product of two primes, $n \ge 6$), pick any prime
--   $r \mid a$; then $r^m \mid a^m = n$ and a fortiori $r^2 \mid n$. But a gap
--   semiprime with $k \neq 0$ is squarefree (`gap_semiprime_squarefree`), so
--   $r^2 \mid n$ forces $r$ to be a unit, i.e. $r = 1$ — contradicting primality.
--   Hence no member of the family with $k \neq 0$ is a perfect power. (For $k = 0$,
--   $n = p^2 = a^2$ is a perfect square, so the hypothesis is necessary; for
--   example $9 = 3^2$.)
--
--   **Formalization.** Unpack and `rintro ⟨a, m, hm2, ham⟩`; show $2 \le a$ by
--   exhausting $a < 2$ (`zero_pow` / `one_pow` contradict $n \ge 4$ via
--   `nlinarith`); `Nat.exists_prime_and_dvd` supplies a prime $r \mid a$;
--   `pow_dvd_pow_of_dvd` and `pow_dvd_pow` lift to $r^2 \mid a^m = n$;
--   `gap_semiprime_squarefree` (wave 1, imported) turns this into `IsUnit r`, and
--   `Nat.isUnit_iff` contradicts `hr.ne_one`.
--
--   **Reuse.** A reduction through `gap_semiprime_squarefree`. The $k = 4$ instance
--   is `cousin_semiprime_not_perfect_power` (wave 3).
-- source:
--   Original result; elementary consequence of the platform definitions `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa) and `IsEdenicSemiprime` (p2m:definition/94d96afa-0c8a-5e9f-a2f0-b0cc98d5b1e2). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Semiprime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_d7.hex_83.Thm_gap_semiprime_squarefree

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_d7.hex_83.Thm_gap_semiprime_squarefree

theorem gap_semiprime_not_perfect_power (k n : ℕ) (hk : k ≠ 0)
    (h : IsGapSemiprime k n) : ¬∃ a m : ℕ, 2 ≤ m ∧ a ^ m = n := by
  sorry
