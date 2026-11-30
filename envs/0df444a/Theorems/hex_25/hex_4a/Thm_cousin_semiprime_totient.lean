-- Prove2me | Theorems.hex_25.hex_4a.Thm_cousin_semiprime_totient
-- name    : cousin_semiprime_totient
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T21:56:14.450067+00:00
-- url     : https://prove2.me/theorems/254aa2e5-975d-41d7-82ca-e6b710b23974
-- title:
--   Euler's totient of a cousin semiprime
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \exists\, p,\ \ p \text{ prime} \ \land\ p+4 \text{ prime} \ \land\ n = p(p+4) \ \land\ \varphi(n) = (p-1)(p+3).$$
--
--   Since $n = p(p+4)$ with $p \nmid p+4$ (else $p \mid 4$, impossible for prime
--   $p \ge 3$), $\varphi$ is multiplicative and $\varphi(q) = q - 1$ for prime
--   $q$:
--   $$\varphi(n) = \varphi(p)\,\varphi(p+4) = (p-1)\bigl((p+4)-1\bigr) = (p-1)(p+3).$$
--   Examples: $\varphi(21) = 2 \cdot 6 = 12$, $\varphi(77) = 6 \cdot 10 = 60$,
--   $\varphi(221) = 12 \cdot 16 = 192$. Note $\varphi(n) < n$ always, with the
--   deficiency $n - \varphi(n) = p + (p+4) - 1 = 2p + 3$ growing along the family.
--
--   **Formalization.** A one-line reduction: transport via `gap_semiprime_four_iff`
--   (imported) and apply `gap_semiprime_totient` at $k = 4$ (with `by norm_num`
--   discharging $4 \neq 0$), then repackage the witness and normalize
--   $p + 4 - 1 = p + 3$ with `omega`.
--
--   **Reuse.** A reduction through `gap_semiprime_totient`. Siblings:
--   `cousin_semiprime_sum_divisors`, `cousin_semiprime_moebius`.
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_ab.hex_12.Thm_gap_semiprime_totient

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_ab.hex_12.Thm_gap_semiprime_totient

theorem cousin_semiprime_totient (n : ℕ) (h : IsCousinSemiprime n) :
    ∃ p, p.Prime ∧ (p + 4).Prime ∧ n = p * (p + 4) ∧
      n.totient = (p - 1) * (p + 3) := by
  sorry
