-- Prove2me | Theorems.hex_42.hex_f1.Thm_Prove2MeLiTinyGrowth_unbounded_quarter_power_ratio
-- name    : Prove2MeLiTinyGrowth.unbounded_quarter_power_ratio
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:11.117036+00:00
-- url     : https://prove2.me/theorems/42f1604c-7671-5dc0-9569-1a07b47fac7e
-- title:
--   Unbounded quarter-power normalized tiny term
-- statement:
--   For every positive real C and every natural N, there exists n≥N with n>0 such that the modulus of the tiny Li–Keiper coefficient at n exceeds C times the real fourth root of n. [Original source](https://arxiv.org/pdf/1903.06233) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/merlini-sala-sala/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/merlini-sala-sala/AUDIT.md)
-- source:
--   Merlini, Sala and Sala, A numerical comment on the “tiny” oscillations and a heuristic “conjecture”, conclusion, and arXiv:1907.01903 introduction, https://arxiv.org/pdf/1903.06233

import Definitions.hex_f9.hex_48.Def_Prove2MeLiTinyGrowth

open Prove2MeLiTinyGrowth

open scoped BigOperators

theorem Prove2MeLiTinyGrowth.unbounded_quarter_power_ratio :
    ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧
      C * (n : ℝ)^((1 : ℝ)/4) < ‖tiny n‖ := by sorry
