-- Prove2me | Theorems.hex_0b.hex_16.Thm_Prove2MeMixedLurothInterval_mixed_interval
-- name    : Prove2MeMixedLurothInterval.mixed_interval
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:53:23.121848+00:00
-- url     : https://prove2.me/theorems/0b16b0d2-4458-574b-a12f-d98e890e3f77
-- title:
--   Closed interval for the mixed bounded-digit sum
-- statement:
--   Every real number from 2879/3520 through 2 is the sum of infinite Lüroth expansions with digits in {2,3} and {2,3,4} respectively. [Original source](https://arxiv.org/html/2506.12513v2#S2.SS1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gravgaard-lee-mixed-luroth/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gravgaard-lee-mixed-luroth/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/GravgaardLeeMixedLuroth.lean)
-- source:
--   Gravgaard and Lee, Decomposition of real numbers into sums of Lüroth sets, Conjecture 2.2, https://arxiv.org/html/2506.12513v2#S2.SS1

import Definitions.hex_c4.hex_e9.Def_Prove2MeMixedLurothInterval

open Prove2MeMixedLurothInterval

open scoped BigOperators

theorem Prove2MeMixedLurothInterval.mixed_interval :
    Set.Icc (2879 / 3520 : ℝ) 2 ⊆ setSum (upperDigitSet 3) (upperDigitSet 4) := by sorry
