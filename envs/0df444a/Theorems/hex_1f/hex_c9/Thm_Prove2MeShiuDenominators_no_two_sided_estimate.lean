-- Prove2me | Theorems.hex_1f.hex_c9.Thm_Prove2MeShiuDenominators_no_two_sided_estimate
-- name    : Prove2MeShiuDenominators.no_two_sided_estimate
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:28:04.121254+00:00
-- url     : https://prove2.me/theorems/1fc9745a-bee9-5890-a179-a00edac5d9d3
-- title:
--   Failure of the eventual two-sided estimate
-- statement:
--   There are no positive constants c and C for which the counting function at every sufficiently large real x is strictly between c x/log x and C x/log x. [Original question](https://arxiv.org/pdf/1607.02863#page=2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/3dea54fb7c73a22ef50892cfe9905f10eac717c4/results/shiu-harmonic-denominators/PROOF.md) · [Verification](https://github.com/1337isnot1337/solved-conjectures/blob/3dea54fb7c73a22ef50892cfe9905f10eac717c4/results/shiu-harmonic-denominators/REVIEW.md)
-- source:
--   Peter Shiu, The denominators of harmonic numbers, conjecture on p. 2, https://arxiv.org/pdf/1607.02863#page=2

import Definitions.hex_b7.hex_a2.Def_Prove2MeShiuDenominators

theorem Prove2MeShiuDenominators.no_two_sided_estimate :
    ¬ ∃ c C X : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, X < x →
      c * x / Real.log x < (Prove2MeShiuDenominators.count x : ℝ) ∧
      (Prove2MeShiuDenominators.count x : ℝ) < C * x / Real.log x := by sorry
