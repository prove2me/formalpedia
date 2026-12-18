-- Prove2me | Theorems.hex_29.hex_42.Thm_InterviewSched_theorem_4
-- name    : InterviewSched.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:44.505229+00:00
-- url     : https://prove2.me/theorems/2942a217-0d81-575d-99b8-4c9ea28e540a
-- title:
--   Theorem 4 — Positions view applicants as ex-ante equivalent ⇒ Algorithm 1 terminates with an interim-stable matching, and its expected number of interviews is at…
-- statement:
--   Theorem 4 (arXiv:2602.20358v2, p. 9). If the `m` positions view the `n` applicants as ex-ante equivalent, Algorithm 1 terminates with an interim-stable matching on every realization, and its expected number of interviews is at most `4m`.
--
--   Differences from the source:
--   - encoding: "terminates" → Terminates: the run from the empty start has stopped after 2nm + m iterations (and T ≤ 2nm + m); reason: every iteration adds a new interview, a new rejection, or matches an unmatched position; an explicit bound is a stronger form of termination
--   - encoding: the expected number of interviews (rounds) → the lower Lebesgue integral ∫⁻ of the ℕ-valued count under the product law I.law, together with a Measurable conjunct for the count; reason: the count is bounded by nm, so for a measurable count ∫⁻ is its expectation; the conjunct rules out the lower-integral value of a non-measurable function
-- source:
--   arXiv:2602.20358v2, Theorem 4, p. 9 (PDF 9)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Theorem 4 (p. 9). If the `m` positions view the `n` applicants as ex-ante equivalent, Algorithm 1
terminates with an interim-stable matching on every realization, and its expected number of
interviews is at most `4m`. -/
theorem theorem_4 {n m : ℕ} (I : Instance n m) (hI : I.PositionsExAnteEquiv) :
    (∀ ω, Terminates I ω State.empty ∧ IsInterimStable I ω (alg1 I ω).Z (alg1 I ω).μ) ∧
      Measurable (fun ω => (alg1 I ω).Z.card) ∧
      ∫⁻ ω, ((alg1 I ω).Z.card : ℝ≥0∞) ∂I.law ≤ 4 * (m : ℝ≥0∞) := by sorry

end InterviewSched
