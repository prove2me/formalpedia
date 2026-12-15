-- Prove2me | Theorems.hex_0c.hex_53.Thm_Prove2MeSteinerbergerFeldheimTail_both_uniform_violations
-- name    : Prove2MeSteinerbergerFeldheimTail.both_uniform_violations
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T03:58:44.252981+00:00
-- url     : https://prove2.me/theorems/0c533d77-beae-50f9-b383-db0ed6478f3f
-- title:
--   Both strict violations at every positive threshold
-- statement:
--   The law is a probability measure with finite mean and the explicit positive tail. It has a positive median m, and for every z>0 the tail-event ratio is less than 2 log(2)z/m and less than 2z divided by the mean. [Original source](https://arxiv.org/pdf/1801.00663v3#page=3) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-feldheim-tail/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-feldheim-tail/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-feldheim-tail/LEAN-AUDIT.md)
-- source:
--   Steinerberger, A Sharp Estimate for Probability Distributions, §1.3; also Some Open Problems §24, Questions 1 and 2, https://arxiv.org/pdf/1801.00663v3#page=3

import Definitions.hex_d9.hex_b6.Def_Prove2MeSteinerbergerFeldheimTail

open Prove2MeSteinerbergerFeldheimTail

open scoped BigOperators

theorem Prove2MeSteinerbergerFeldheimTail.both_uniform_violations :
    MeasureTheory.IsProbabilityMeasure law ∧
    MeasureTheory.Integrable (fun x : ℝ => x) law ∧
    (∀ z : ℝ, 0 ≤ z → (law (Set.Ioi z)).toReal=Real.exp (-z-z^2/200)) ∧
    ∃ m : ℝ, 0 < m ∧ law (Set.Iic m)=1/2 ∧
      ∀ z : ℝ, 0 < z → 0 < denominator z ∧
      ratio z < 2*Real.log 2*z/m ∧ ratio z < 2*z/mean := by sorry
