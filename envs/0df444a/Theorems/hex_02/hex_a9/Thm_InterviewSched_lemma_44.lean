-- Prove2me | Theorems.hex_02.hex_a9.Thm_InterviewSched_lemma_44
-- name    : InterviewSched.lemma_44
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:36.759739+00:00
-- url     : https://prove2.me/theorems/02a9ddcc-da95-5609-a8ad-01193f0738c3
-- title:
--   Lemma 44 — m ≥ n + ⌈10 log₂ n⌉ − 1 ⇒ E[# interview rounds of Algorithm 2] ≤ 4 + log₂ n.
-- statement:
--   Lemma 44 (arXiv:2602.20358v2, p. 45). For bilaterally ex-ante equivalent instances with `m ≥ n + ⌈10 log₂ n⌉ − 1`, the expected number of interview rounds of Algorithm 2 is at most `4 + log₂ n`.
--
--   Differences from the source:
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
--   - encoding: the expected number of interviews (rounds) → the lower Lebesgue integral ∫⁻ of the ℕ-valued count under the product law I.law, together with a Measurable conjunct for the count; reason: the count is bounded by nm, so for a measurable count ∫⁻ is its expectation; the conjunct rules out the lower-integral value of a non-measurable function
-- source:
--   arXiv:2602.20358v2, Lemma 44, p. 45 (PDF 45)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 44 (p. 45). For bilaterally ex-ante equivalent instances with `m ≥ n + ⌈10 log₂ n⌉ − 1`,
the expected number of interview rounds of Algorithm 2 is at most `4 + log₂ n`. -/
theorem lemma_44 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hm : n + kLog n ≤ m + 1)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) :
    Measurable (fun ω => (alg2 I ω sel).rounds) ∧
        ∫⁻ ω, ((alg2 I ω sel).rounds : ℝ≥0∞) ∂I.law ≤ ENNReal.ofReal (4 + Real.logb 2 n) := by sorry

end InterviewSched
