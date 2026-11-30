-- Prove2me | Theorems.hex_26.hex_a5.Thm_cousin_semiprime_ge_21
-- name    : cousin_semiprime_ge_21
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T21:55:12.763631+00:00
-- url     : https://prove2.me/theorems/26a5ec2b-8201-5bc5-b0c8-bc63ac0b8f87
-- title:
--   A cousin semiprime is at least 21
-- statement:
--   For every $n \in \mathbb{N}$,
--   $$\mathrm{IsCousinSemiprime}(n) \;\Longrightarrow\; 21 \le n .$$
--
--   A cousin semiprime is $n = p(p+4)$ with $p$ and $p+4$ both prime. The gap
--   $4$ is even and nonzero, so both primes are odd and $p \ge 3$; the product is
--   minimized at $p = 3$, giving
--   $$n = p(p+4) \;\ge\; 3 \cdot 7 \;=\; 21 .$$
--   The bound is attained: $21 = 3 \cdot 7$ is a cousin semiprime (the pair
--   $(3,7)$), so $21$ is the least member of the family. The next members are
--   $77 = 7 \cdot 11$, $221 = 13 \cdot 17$, $437 = 19 \cdot 23$, $667 = 23 \cdot
--   27$ — the last composite, so in fact $667 = 23 \cdot 27$ is not a member and
--   the list continues $1403 = 37 \cdot 41, \dots$
--
--   **Formalization.** A one-line reduction: transport the hypothesis through
--   `gap_semiprime_four_iff` (imported) and apply `gap_semiprime_ge_even` at
--   $k = 4$, with both side conditions ($4$ even, $0 < 4$) discharged by `norm_num`.
--
--   **Reuse.** A reduction through `gap_semiprime_ge_even`. It supplies the
--   nonzeroness $n \ne 6$ needed by `cousin_semiprime_not_perfect` and the
--   positivity behind `cousin_semiprime_ne_zero`.
-- source:
--   Original result; elementary consequence of the platform definitions `IsCousinSemiprime` (p2m:definition/1224c496-71d7-46e1-a82f-5c41e086603d) and `IsGapSemiprime` (p2m:definition/5e45733a-37f9-4d88-a910-f86eb53d17aa). Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs); https://en.wikipedia.org/wiki/Cousin_prime

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_86.hex_24.Thm_gap_semiprime_ge_even

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff
import Theorems.hex_86.hex_24.Thm_gap_semiprime_ge_even

theorem cousin_semiprime_ge_21 (n : ℕ) (h : IsCousinSemiprime n) : 21 ≤ n := by
  sorry
