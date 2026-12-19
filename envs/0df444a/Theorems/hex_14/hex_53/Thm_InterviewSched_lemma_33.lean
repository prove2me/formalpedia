-- Prove2me | Theorems.hex_14.hex_53.Thm_InterviewSched_lemma_33
-- name    : InterviewSched.lemma_33
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:56.894276+00:00
-- url     : https://prove2.me/theorems/145355ea-aa28-5512-b631-9807966209f4
-- title:
--   Lemma 33 — k = ⌈10 log₂ n⌉ ⇒ P(k-eventual-happiness for applicants) ≥ (1 − n⁻¹⁰)ⁿ.
-- statement:
--   Lemma 33 (arXiv:2602.20358v2, p. 31). Bilaterally ex-ante equivalent, `m ≥ n`, `k = ⌈10 log₂ n⌉`: `p_D ≥ (1 − 1/n¹⁰)ⁿ`.
--
--   Differences from the source:
--   - encoding: the probability of the event → I.law of the event together with a MeasurableSet conjunct; reason: excludes the outer-measure value of a non-measurable set; I.law is the product of all priors (Section 2.2: interview results are independent samples)
-- source:
--   arXiv:2602.20358v2, Lemma 33, p. 31 (PDF 31)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 33 (p. 31). Bilaterally ex-ante equivalent, `m ≥ n`, `k = ⌈10 log₂ n⌉`:
`p_D ≥ (1 − 1/n¹⁰)ⁿ`. -/
theorem lemma_33 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ) (hk : k = kLog n) :
    MeasurableSet {ω | Alg1HappyApplicants I ω k} ∧
      ENNReal.ofReal ((1 - 1 / (n : ℝ) ^ 10) ^ n) ≤ I.law {ω | Alg1HappyApplicants I ω k} := by sorry

end InterviewSched
