-- Prove2me | Theorems.hex_25.hex_bf.Thm_InterviewSched_lemma_32
-- name    : InterviewSched.lemma_32
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:19.375006+00:00
-- url     : https://prove2.me/theorems/25bf2bfb-8e6f-5fe9-9052-41c06c62f8b4
-- title:
--   Lemma 32 (corrected: ≥ instead of =) — Printed: for k ≤ m, P(k-eventual-happiness for applicants) = (1 − 2⁻ᵏ)ⁿ exactly. The equality fails (n = m = k = 2 gives 21/32, not 9/16); draft the…
-- statement:
--   Lemma 32 (arXiv:2602.20358v2, p. 31). Bilaterally ex-ante equivalent, `m ≥ n`, `k ≤ m`. The probability `p_D` that the run of Algorithm 1 satisfies k-eventual-happiness for applicants is at least `(1 − (1/2)^k)ⁿ` (the printed equality is false: for `n = m = k = 2`, `p_D = 21/32 ≠ 9/16`).
--
--   Differences from the source:
--   - correction: "pD = (1 − (1/2)^k)^n" → I.law(D) ≥ (1 − (1/2)^k)^n; reason: the equality is false: n = m = k = 2, P(D) = 21/32 ≠ 9/16 (exact computation; Monte Carlo 0.6567 with 4·10⁵ runs); the proof's coupling only gives ≥, and every later use (Corollaries 32.1-32.2, Lemma 33) needs only ≥ (DISPROOF.md)
--   - encoding: the probability of the event → I.law of the event together with a MeasurableSet conjunct; reason: excludes the outer-measure value of a non-measurable set; I.law is the product of all priors (Section 2.2: interview results are independent samples)
-- source:
--   arXiv:2602.20358v2, Lemma 32, p. 31 (PDF 31)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 32 (p. 31), corrected. Bilaterally ex-ante equivalent, `m ≥ n`, `k ≤ m`. The probability
`p_D` that the run of Algorithm 1 satisfies k-eventual-happiness for applicants is at least
`(1 − (1/2)^k)ⁿ` (the printed equality is false: for `n = m = k = 2`, `p_D = 21/32 ≠ 9/16`). -/
theorem lemma_32 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hkm : k ≤ m) :
    MeasurableSet {ω | Alg1HappyApplicants I ω k} ∧
      ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ k) ^ n) ≤ I.law {ω | Alg1HappyApplicants I ω k} := by sorry

end InterviewSched
