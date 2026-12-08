-- Prove2me | Theorems.hex_47.hex_09.Thm_Prove2MeShiuDenominators_multiplicative_gaps
-- name    : Prove2MeShiuDenominators.multiplicative_gaps
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:26:50.619585+00:00
-- url     : https://prove2.me/theorems/4709c41c-c5bc-5cdf-8a98-7ede8981efaa
-- title:
--   Multiplicative intervals without full denominators
-- statement:
--   For every integer K of at least three, arbitrarily large real scales R have the property that every integer in the closed interval from 2R to KR has a denominator smaller than its least common multiple. [Original question](https://arxiv.org/pdf/1607.02863#page=2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/3dea54fb7c73a22ef50892cfe9905f10eac717c4/results/shiu-harmonic-denominators/PROOF.md) · [Verification](https://github.com/1337isnot1337/solved-conjectures/blob/3dea54fb7c73a22ef50892cfe9905f10eac717c4/results/shiu-harmonic-denominators/REVIEW.md)
-- source:
--   Peter Shiu, The denominators of harmonic numbers, conjecture on p. 2, https://arxiv.org/pdf/1607.02863#page=2

import Definitions.hex_b7.hex_a2.Def_Prove2MeShiuDenominators

theorem Prove2MeShiuDenominators.multiplicative_gaps (K : ℕ) (hK : 3 ≤ K) (B : ℝ) :
    ∃ R : ℝ, B < R ∧ ∀ n : ℕ, 2 * R ≤ (n : ℝ) → (n : ℝ) ≤ (K : ℝ) * R →
      Prove2MeShiuDenominators.denominator n < Prove2MeShiuDenominators.commonMultiple n := by sorry
