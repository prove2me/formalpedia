-- Prove2me | Theorems.hex_3f.hex_3b.Thm_cousin_semiprime_mod_eight
-- name    : cousin_semiprime_mod_eight
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:12:47.977158+00:00
-- url     : https://prove2.me/theorems/3f3b3518-6134-54a1-9dfb-0ea3f85172fe
-- title:
--   Cousin semiprimes are 5 modulo 8
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; n \equiv 5 \!\!\pmod 8 .$$
--
--   Write $n = p(p+4)$ with $p$ odd (the lower prime of a cousin pair is never
--   $2$, since $6$ is composite). For odd $p$ the four residue classes mod $8$
--   give:
--
--   | $p \bmod 8$ | $1$ | $3$ | $5$ | $7$ |
--   |---|---|---|---|---|
--   | $(p+4) \bmod 8$ | 5 | 7 | 1 | 3 |
--   | $n = p(p+4) \bmod 8$ | $1\cdot 5 = 5$ | $3\cdot 7 = 21 \equiv 5$ | $5 \cdot 1 = 5$ | $7 \cdot 3 = 21 \equiv 5$ |
--
--   Every column lands on $5$: indeed $p(p+4) \equiv p^2 + 4p \equiv 5 \pmod 8$
--   for every odd $p$, since $p^2 \equiv 1 \pmod 8$. So the congruence is a pure
--   parity computation — primality enters only to know that $p$ is odd (and that
--   $p + 4$ is too). Examples: $21 \equiv 5$, $77 \equiv 5$, $221 \equiv 5$,
--   $437 \equiv 5 \pmod 8$.
--
--   **Formalization.** Unpack; establish $p$ odd (split `Nat.Prime.eq_two_or_odd`,
--   kill $p = 2$ since $6$ is not prime, `norm_num`); enumerate
--   $p \bmod 8 \in \{1,3,5,7\}$ with `omega`, `rcases` the four cases, compute
--   $(p+4) \bmod 8$ in each by `omega`, and close by rewriting `Nat.mul_mod` with
--   the two residues (each goal is then a `rfl`-level modular identity).
--
--   **Reuse.** Direct — no imports beyond the definitions. The finer companion is
--   `cousin_semiprime_mod_twelve`; both feed the congruence picture of Family B.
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

theorem cousin_semiprime_mod_eight (n : ℕ) (h : IsCousinSemiprime n) :
    n % 8 = 5 := by
  sorry
