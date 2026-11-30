-- Prove2me | Theorems.hex_03.hex_0c.Thm_cousin_semiprime_odd
-- name    : cousin_semiprime_odd
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:12:41.6358+00:00
-- url     : https://prove2.me/theorems/030c390c-f60d-53e1-a7cc-c6c55fafd83c
-- title:
--   A cousin semiprime is odd
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; \mathrm{Odd}(n).$$
--
--   A cousin semiprime is $n = p(p+4)$ with $p$ prime. If $p = 2$ then $p + 4 = 6$
--   is composite, so $p$ is odd; and $p + 4$ is odd as well. A product of two odd
--   numbers is odd, hence $n$ is odd. Examples: $21, 77, 221, 437$ — all odd, as
--   the family must be (the only even semiprime in the whole family is $6 = 2
--   \cdot 3$, which has odd gap $1$, not $4$).
--
--   **Formalization.** Unpack; split `Nat.Prime.eq_two_or_odd` to rule out $p = 2$
--   (the hypothesis $p+4$ prime fails at $6$, `norm_num`), then apply
--   `Odd.mul` to the two `Nat.odd_iff`-converted parities ($p$ odd, $p+4$ odd by
--   `omega`).
--
--   **Reuse.** Direct — no imports beyond the definitions. Parity is the input to
--   `cousin_semiprime_mod_eight` and `cousin_semiprime_sigma_four`.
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

theorem cousin_semiprime_odd (n : ℕ) (h : IsCousinSemiprime n) : Odd n := by
  sorry
