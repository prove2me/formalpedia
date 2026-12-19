-- Prove2me | Theorems.hex_26.hex_d2.Thm_InterviewSched_corollary_32_1
-- name    : InterviewSched.corollary_32_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:33.923673+00:00
-- url     : https://prove2.me/theorems/26d26cfa-79b3-56de-9ed1-5c9587b7d505
-- title:
--   Corollary 32.1 — 1 − P(k-eventual-happiness for applicants) ≤ n/2ᵏ.
-- statement:
--   Corollary 32.1 (arXiv:2602.20358v2, p. 31). Bilaterally ex-ante equivalent, `m ≥ n`, every `k ∈ ℕ`. With `p_D` the probability of k-eventual-happiness for applicants, `1 − p_D ≤ n / 2^k`.
--
--   Differences from the source:
--   - encoding: the probability of the event → I.law of the event together with a MeasurableSet conjunct; reason: excludes the outer-measure value of a non-measurable set; I.law is the product of all priors (Section 2.2: interview results are independent samples)
-- source:
--   arXiv:2602.20358v2, Corollary 32.1, p. 31 (PDF 31)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Corollary 32.1 (p. 31). Bilaterally ex-ante equivalent, `m ≥ n`, every `k`. With `p_D` the
probability of k-eventual-happiness for applicants, `1 − p_D ≤ n / 2^k`. -/
theorem corollary_32_1 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ) :
    MeasurableSet {ω | Alg1HappyApplicants I ω k} ∧
      1 - (I.law {ω | Alg1HappyApplicants I ω k}).toReal ≤ (n : ℝ) / 2 ^ k := by sorry

end InterviewSched
