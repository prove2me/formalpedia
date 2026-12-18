-- Prove2me | Theorems.hex_3d.hex_83.Thm_InterviewSched_theorem_2
-- name    : InterviewSched.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:47.606557+00:00
-- url     : https://prove2.me/theorems/3d83e3b7-a51f-5109-a0ed-d47fe8adb7f6
-- title:
--   Theorem 2 — Algorithm 2 always terminates interim stable; in bilaterally ex-ante equivalent markets with m ≥ n it uses O(log³ n) expected rounds and at most 2n +…
-- statement:
--   Theorem 2 (arXiv:2602.20358v2, p. 3). Algorithm 2 (any choice of maximum matchings) always terminates with an interim-stable matching; in bilaterally ex-ante equivalent settings with `m ≥ n` its expected number of interview rounds is `O(log³ n)` and its expected number of interviews is `2n + O(log³ n)`; when `n = m`, with probability `1 − O(n⁻³)` every agent participates in at most `O(log n)` interviews; and when `m ≥ n + ⌈10 log₂ n⌉` its expected number of interview rounds is at most `4 + log₂ n`.
--
--   Differences from the source:
--   - reading: "There exists an algorithm that conducts interviews in parallel (Algorithm 2)" → the properties are stated about alg2, for every maximum-matching selector; reason: the existential is witnessed by Algorithm 2
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
--   - encoding: "always terminates" → Alg2Run.Terminated: Phase 1 ends by its loop condition or the fallback, the Phase-2 run of Algorithm 1 stops, Phase 3's DA stops; reason: termination of each phase within its explicit step budget
--   - reading: "expected number of interview rounds is O(log³ n)" → ∃ C > 0, ∃ N, ∀ n ≥ N, ∀ m with n ≤ m, every instance and selector: E[rounds] ≤ C·(log₂ n)³; reason: O(·) as an upper bound with constants uniform in m, the instance and the selector; log base 2
--   - reading: "E[number of interviews] is 2·n + O(log³ n)" → ∃ C > 0, ∃ N, ∀ n ≥ N, ∀ m with n ≤ m, every instance of the class: E[number of interviews] ≤ 2n + C·(log₂ n)³; reason: upper-bound reading used by the proofs (Lemmas 36-37 bound E[Y] from above; p. 3 "the upper bound of about 2 interviews per applicant"); C and N uniform in m and the instance; log base 2 (footnote 5)
--   - reading: "when n = m, with high probability every agent participates in at most O(log n) interviews" → for m = n: ∃ C₁ C₂ > 0, N, probability ≥ 1 − C₂/n³ that every agent has ≤ C₁·log₂ n interviews; reason: pinned by Lemma 16, which the proof of Theorem 2 invokes (p. 17)
--   - encoding: "interview rounds" → Alg2Run.rounds: one per Phase-1 loop iteration that conducts its interviews, one per Phase-2 interview, one per Subroutine-6 pass with a new interview; reason: PDF 43: "each interview in Phase 2 is interpreted as a single parallel interview round"
--   - encoding: the expected number of interviews (rounds) → the lower Lebesgue integral ∫⁻ of the ℕ-valued count under the product law I.law, together with a Measurable conjunct for the count; reason: the count is bounded by nm, so for a measurable count ∫⁻ is its expectation; the conjunct rules out the lower-integral value of a non-measurable function
--   - encoding: the probability of the event → I.law of the event together with a MeasurableSet conjunct; reason: excludes the outer-measure value of a non-measurable set; I.law is the product of all priors (Section 2.2: interview results are independent samples)
-- source:
--   arXiv:2602.20358v2, Theorem 2, p. 3 (PDF 3)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Theorem 2 (p. 3; restated p. 15). Algorithm 2 (any choice of maximum matchings) always
terminates with an interim-stable matching; in bilaterally ex-ante equivalent settings with `m ≥ n`
its expected number of interview rounds is `O(log³ n)` and its expected number of interviews is
`2n + O(log³ n)`; when `n = m`, with probability `1 − O(n⁻³)` every agent participates in at most
`O(log n)` interviews; and when `m ≥ n + ⌈10 log₂ n⌉` its expected number of interview rounds is at
most `4 + log₂ n`. -/
theorem theorem_2 :
    (∀ (n m : ℕ) (I : Instance n m), n ≤ m → ∀ sel : Selector n m, IsMaxMatchingSelector sel →
      ∀ ω : ValueTable n m, Alg2Run.Terminated I ω (alg2 I ω sel) ∧
        IsInterimStable I ω (alg2 I ω sel).final.Z (alg2 I ω sel).final.μ) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n m, IsMaxMatchingSelector sel →
      Measurable (fun ω => (alg2 I ω sel).rounds) ∧
        ∫⁻ ω, ((alg2 I ω sel).rounds : ℝ≥0∞) ∂I.law ≤ ENNReal.ofReal (C * Real.logb 2 n ^ 3)) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n m, IsMaxMatchingSelector sel →
      Measurable (fun ω => (alg2 I ω sel).final.Z.card) ∧
        ∫⁻ ω, ((alg2 I ω sel).final.Z.card : ℝ≥0∞) ∂I.law ≤
          ENNReal.ofReal (2 * n + C * Real.logb 2 n ^ 3)) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ I : Instance n n, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n n, IsMaxMatchingSelector sel →
      MeasurableSet {ω | (∀ i : Fin n, (appCount (alg2 I ω sel).final.Z i : ℝ) ≤ C₁ * Real.logb 2 n) ∧
          ∀ j : Fin n, (posCount (alg2 I ω sel).final.Z j : ℝ) ≤ C₁ * Real.logb 2 n} ∧
        ENNReal.ofReal (1 - C₂ / (n : ℝ) ^ 3) ≤ I.law {ω | (∀ i : Fin n, (appCount (alg2 I ω sel).final.Z i : ℝ) ≤ C₁ * Real.logb 2 n) ∧
          ∀ j : Fin n, (posCount (alg2 I ω sel).final.Z j : ℝ) ≤ C₁ * Real.logb 2 n}) ∧
    (∀ (n m : ℕ), n + kLog n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n m, IsMaxMatchingSelector sel →
      Measurable (fun ω => (alg2 I ω sel).rounds) ∧
        ∫⁻ ω, ((alg2 I ω sel).rounds : ℝ≥0∞) ∂I.law ≤ ENNReal.ofReal (4 + Real.logb 2 n)) := by sorry

end InterviewSched
