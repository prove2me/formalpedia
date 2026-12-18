-- Prove2me | Theorems.hex_17.hex_5c.Thm_InterviewSched_proposition_18
-- name    : InterviewSched.proposition_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:18:32.503727+00:00
-- url     : https://prove2.me/theorems/175c6bae-98e4-5b20-8809-d732f02630cf
-- title:
--   Proposition 18 (corrected: no realized ties in (ii)) — Bilaterally ex-ante equivalent, m ≥ n: w.p. 1 − O(n⁻³) both algorithms end with every applicant interim-liking her match; whenever that…
-- statement:
--   Proposition 18 (arXiv:2602.20358v2, p. 18). Proposition 18 (p. 18), corrected in (ii). (i) For bilaterally ex-ante equivalent instances with `m ≥ n`, with probability at least `1 − O(n⁻³)` both Algorithms 1 and 2 (on the same realization) terminate with a matching in which every applicant interim likes her match. (ii) In every such case (and when the final interview set has no interim tie involving a realized value), the applicant-proposing DA on the applicants' preferences induced only by realized interview values is interim stable.
--
--   Differences from the source:
--   - reading: "With probability at least 1 − O(n⁻³), both Algorithms 1 and 2 terminate with a matching in which every applicant interim likes her matched position" → ∃ C > 0, N, ∀ n ≥ N, ∀ m ≥ n, every instance and selector: I.law{both runs on the same ω end with every applicant matched to a position she interim likes} ≥ 1 − C/n³; reason: one joint event on the common value table; constants uniform in m, the instance and the selector
--   - encoding: the probability of the event → I.law of the event together with a MeasurableSet conjunct; reason: excludes the outer-measure value of a non-measurable set; I.law is the product of all priors (Section 2.2: interview results are independent samples)
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
--   - reading: Algorithm 5, line 1: "∃ ai such that µ(ai) = ai …" (any unmatched applicant proposes) → the least-index such applicant proposes first; a position accepts only a strict interim improvement (line 3) and keeps its incumbent on a tie; reason: the paper leaves the proposal order free; fixing one order is an instance of the printed algorithm
--   - correction: "In every such case, the matching obtained by running the applicant-proposing DA … is interim stable" (no tie condition) → added premise NoRealizedTies I ω Z: no interim tie involves a realized value (for (a_i,p_j) ∈ Z, v_{i,j} differs from a_i's interim utility for every other position and u_{j,i} from p_j's for every other applicant); reason: the printed claim is false with ties: n = m = 3, V = U = 1 (priors uniform on [0,2]), a1, a2 interviewed p1, p2 with v = 1.6, 1.4, a3 interviewed p2, p3 with v = 1.6, 1.4; u(p1,a1) = u(p1,a2) = 1.9, u(p2,a1) = 1.8 > u(p2,a3) = 1.6 > u(p2,a2) = 1.4, u(p3,a3) = 1.9; µ = {a1p2, a2p1, a3p3} is interim stable and satisfies the hypothesis, but DA (least index first, incumbent kept on ties) gives a2 the non-interviewed p3. The proof's "applicant-optimal stable matching" step needs strict preferences; the excluded realizations have probability 0 under continuous priors (DISPROOF.md)
-- source:
--   arXiv:2602.20358v2, Proposition 18, p. 18 (PDF 18)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Proposition 18 (p. 18), corrected in (ii). (i) For bilaterally ex-ante equivalent instances with
`m ≥ n`, with probability at least `1 − O(n⁻³)` both Algorithms 1 and 2 (on the same realization)
terminate with a matching in which every applicant interim likes her match. (ii) In every such case
(and when the final interview set has no interim tie involving a realized value), the
applicant-proposing DA on the applicants' preferences induced only by realized interview values is
interim stable. -/
theorem proposition_18 :
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n m, IsMaxMatchingSelector sel →
      MeasurableSet {ω | (∀ i : Fin n, ∃ j, (alg1 I ω).μ i = some j ∧ LikesApp I ω (alg1 I ω).Z i j) ∧
          ∀ i : Fin n, ∃ j, (alg2 I ω sel).final.μ i = some j ∧
            LikesApp I ω (alg2 I ω sel).final.Z i j} ∧
        ENNReal.ofReal (1 - C / (n : ℝ) ^ 3) ≤ I.law {ω | (∀ i : Fin n, ∃ j, (alg1 I ω).μ i = some j ∧ LikesApp I ω (alg1 I ω).Z i j) ∧
          ∀ i : Fin n, ∃ j, (alg2 I ω sel).final.μ i = some j ∧
            LikesApp I ω (alg2 I ω sel).final.Z i j}) ∧
    (∀ (n m : ℕ) (I : Instance n m), I.BilaterallyExAnteEquiv → n ≤ m →
      ∀ sel : Selector n m, IsMaxMatchingSelector sel → ∀ ω : ValueTable n m,
      ((∀ i : Fin n, ∃ j, (alg1 I ω).μ i = some j ∧ LikesApp I ω (alg1 I ω).Z i j) →
        NoRealizedTies I ω (alg1 I ω).Z →
        IsInterimStable I ω (alg1 I ω).Z
          (daFromEmpty I ω (alg1 I ω).Z (interviewedLists (alg1 I ω).Z))) ∧
      ((∀ i : Fin n, ∃ j, (alg2 I ω sel).final.μ i = some j ∧
          LikesApp I ω (alg2 I ω sel).final.Z i j) →
        NoRealizedTies I ω (alg2 I ω sel).final.Z →
        IsInterimStable I ω (alg2 I ω sel).final.Z
          (daFromEmpty I ω (alg2 I ω sel).final.Z (interviewedLists (alg2 I ω sel).final.Z)))) := by sorry

end InterviewSched
