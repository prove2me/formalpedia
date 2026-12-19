-- Prove2me | Theorems.hex_17.hex_ef.Thm_InterviewSched_lemma_31
-- name    : InterviewSched.lemma_31
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:30.180784+00:00
-- url     : https://prove2.me/theorems/17ef599b-fca0-56ac-ba68-596b4d2276db
-- title:
--   Lemma 31 — k = ⌈10 log₂ n⌉, n ≤ m < n + k − 1: P(every position with ≥ k interviews mutually interim-likes one of its first k interviewees) ≥ (1 − n⁻⁴)^{n+k−1}.
-- statement:
--   Lemma 31 (arXiv:2602.20358v2, p. 30). Bilaterally ex-ante equivalent, `k = ⌈10 log₂ n⌉`, `n + k − 1 > m ≥ n`. With probability at least `(1 − 1/n⁴)^{n+k−1}`, every position that has participated in `k` interviews and at least one of the applicants of its first `k` interviews interim like each other.
--
--   Differences from the source:
--   - encoding: the probability of the event → I.law of the event together with a MeasurableSet conjunct; reason: excludes the outer-measure value of a non-measurable set; I.law is the product of all priors (Section 2.2: interview results are independent samples)
--   - reading: "every position that has participated in k interviews … at least one of its interviewed applicants" → temporal reading over its first k interviews; reason: as in Lemma 30
-- source:
--   arXiv:2602.20358v2, Lemma 31, p. 30 (PDF 30)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 31 (p. 30). Bilaterally ex-ante equivalent, `k = ⌈10 log₂ n⌉`, `n + k − 1 > m ≥ n`. With
probability at least `(1 − 1/n⁴)^{n+k−1}`, every position that has participated in `k` interviews
and at least one of the applicants of its first `k` interviews interim like each other. -/
theorem lemma_31 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : k = kLog n) (hmk : m + 1 < n + k) :
    MeasurableSet {ω | ∀ t (j : Fin m), posCount (alg1Trace I ω t).Z j = k →
        ∃ i, LikeEachOther I ω (alg1Trace I ω t).Z i j} ∧
      ENNReal.ofReal ((1 - 1 / (n : ℝ) ^ 4) ^ (n + k - 1)) ≤ I.law {ω | ∀ t (j : Fin m), posCount (alg1Trace I ω t).Z j = k →
        ∃ i, LikeEachOther I ω (alg1Trace I ω t).Z i j} := by sorry

end InterviewSched
