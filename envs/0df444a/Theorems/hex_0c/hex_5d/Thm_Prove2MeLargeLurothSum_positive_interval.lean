-- Prove2me | Theorems.hex_0c.hex_5d.Thm_Prove2MeLargeLurothSum_positive_interval
-- name    : Prove2MeLargeLurothSum.positive_interval
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:57.53247+00:00
-- url     : https://prove2.me/theorems/0c5d3759-111c-555f-8cf4-a04d4dff84dc
-- title:
--   The interval for every lower digit bound
-- statement:
--   For every natural k≥2 and every real x with 0<x≤1/(k−1), x is a sum of two infinite Lüroth expansions each of whose digits is at least k. [Original source](https://arxiv.org/html/2506.12513v2#S2.SS2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gravgaard-lee-large-luroth/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gravgaard-lee-large-luroth/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/GravgaardLeeLargeLuroth.lean)
-- source:
--   Gravgaard and Lee, Decomposition of real numbers into sums of Lüroth sets, Conjecture 2.12, https://arxiv.org/html/2506.12513v2#S2.SS2

import Definitions.hex_72.hex_fb.Def_Prove2MeLargeLurothSum

open Prove2MeLargeLurothSum

open scoped BigOperators

theorem Prove2MeLargeLurothSum.positive_interval (k : ℕ) (hk : 2 ≤ k) :
    Set.Ioc 0 (1 / ((k : ℝ) - 1)) ⊆ setSum (lowerDigitSet k) (lowerDigitSet k) := by sorry
