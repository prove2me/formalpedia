-- Prove2me | Theorems.hex_35.hex_d1.Thm_InterviewSched_lemma_39
-- name    : InterviewSched.lemma_39
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:39.567423+00:00
-- url     : https://prove2.me/theorems/35d14f07-ee55-575e-ac0d-8e8b85effe3f
-- title:
--   Lemma 39 — With probability 1 − O(n⁻³), every applicant and every position has O(log n) interviews in Algorithm 1.
-- statement:
--   Lemma 39 (arXiv:2602.20358v2, p. 37). For bilaterally ex-ante equivalent instances with `m ≥ n`, with probability `1 − O(n⁻³)` every agent (applicant or position) conducts at most `O(log n)` interviews in Algorithm 1.
--
--   Differences from the source:
--   - reading: "with probability 1 − O(n⁻³), every agent conducts at most O(log n) interviews" → ∃ C₁ C₂ > 0, ∃ N, ∀ n ≥ N, ∀ m with n ≤ m, every instance: I.law{every applicant and every position has ≤ C₁·log₂ n interviews in Algorithm 1} ≥ 1 − C₂/n³; reason: the paper's O(·) convention; "agent" means applicant or position (Section 2.1); constants uniform in m and the instance
--   - encoding: the probability of the event → I.law of the event together with a MeasurableSet conjunct; reason: excludes the outer-measure value of a non-measurable set; I.law is the product of all priors (Section 2.2: interview results are independent samples)
-- source:
--   arXiv:2602.20358v2, Lemma 39, p. 37 (PDF 37)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 39 (p. 37). For bilaterally ex-ante equivalent instances with `m ≥ n`, with probability
`1 − O(n⁻³)` every agent (applicant or position) conducts at most `O(log n)` interviews in
Algorithm 1. -/
theorem lemma_39 :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      MeasurableSet {ω | (∀ i : Fin n, (appCount (alg1 I ω).Z i : ℝ) ≤ C₁ * Real.logb 2 n) ∧
          ∀ j : Fin m, (posCount (alg1 I ω).Z j : ℝ) ≤ C₁ * Real.logb 2 n} ∧
        ENNReal.ofReal (1 - C₂ / (n : ℝ) ^ 3) ≤ I.law {ω | (∀ i : Fin n, (appCount (alg1 I ω).Z i : ℝ) ≤ C₁ * Real.logb 2 n) ∧
          ∀ j : Fin m, (posCount (alg1 I ω).Z j : ℝ) ≤ C₁ * Real.logb 2 n} := by sorry

end InterviewSched
