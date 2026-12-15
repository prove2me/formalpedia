-- Prove2me | Theorems.hex_23.hex_0d.Thm_Prove2MeCutArithmeticPeriodicity_both_games_exact
-- name    : Prove2MeCutArithmeticPeriodicity.both_games_exact
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:44.446601+00:00
-- url     : https://prove2.me/theorems/230d3319-4170-5722-8edf-4f32561d6a3f
-- title:
--   One exact Grundy function for both cut sets
-- statement:
--   For both cut sets {1,2,8} and {1,2,7,8}, pile sizes 1 through 6 have values 0,1,2,3,1,4. For n=7+12q+r with 0≤r<12, the value is 8q+B_r, with B=(3,2,4,5,6,7,8,9,7,11,9,8). [Original source](https://arxiv.org/abs/1803.02621) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cut-arithmetic-periodicity/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cut-arithmetic-periodicity/README.md)
-- source:
--   Dailly–Duchêne–Larsson–Paris, §3.3 and Open Problem 4, https://arxiv.org/abs/1803.02621

import Definitions.hex_e2.hex_4b.Def_Prove2MeCutArithmeticPeriodicity

open Prove2MeCutArithmeticPeriodicity

open scoped BigOperators

theorem Prove2MeCutArithmeticPeriodicity.both_games_exact :
    SpragueGrundy {1,2,8} sequence ∧ SpragueGrundy {1,2,7,8} sequence := by sorry
