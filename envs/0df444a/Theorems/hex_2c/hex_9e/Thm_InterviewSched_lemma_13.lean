-- Prove2me | Theorems.hex_2c.hex_9e.Thm_InterviewSched_lemma_13
-- name    : InterviewSched.lemma_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:34.544627+00:00
-- url     : https://prove2.me/theorems/2c9e0823-c634-512c-be70-1efb08784ed7
-- title:
--   Lemma 13 — m ≥ n and k-eventual-happiness for Algorithm 2's run ⇒ in Phase 1: (1) every unmatched applicant of A′ gets an interview with an unmatched position…
-- statement:
--   Lemma 13 (arXiv:2602.20358v2, p. 16). Bilaterally ex-ante equivalent, `m ≥ n`, `k` = Algorithm 2's parameter. If k-eventual-happiness for applicants holds for the run of Algorithm 2, then during Phase 1: (1) in every iteration every unmatched applicant of `A′` not rejected by all receives an interview with an unmatched position; (2) no unmatched applicant of `A′` proposes to a position matched at the start of the iteration; (3) every applicant of `A′` is matched to the first position she interim likes from that iteration's DA step on, and stays matched to it throughout Phase 1.
--
--   Differences from the source:
--   - reading: standing assumptions of Section 4 / Appendix B: bilaterally ex-ante equivalent, m ≥ n → hypotheses BilaterallyExAnteEquiv and n ≤ m; reason: the section preamble states them (p. 16, p. 39)
--   - reading: "k" in a statement about Algorithm 2 → k = alg2K n m = max{⌈10 log₂ n⌉, m − n + 1}, Algorithm 2's line-1 parameter; k-bad and k-eventual-happiness evaluated on Algorithm 2's event log with t₀ = its first Phase-2 event; reason: Section 4.2 (p. 16) and Corollaries 39.x ("for Algorithm 2 rather than for Algorithm 1")
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
--   - encoding: an iteration of Algorithm 2 (parallel interviews, then a DA step) → events of Algorithm 2's log: each interview and each proposal is one event with the states before and after it; "next proposal" = the first later proposal event of that applicant; reason: makes "at that moment" and "next proposal" precise; Phase-2 events are exactly Algorithm 1's iterations
--   - reading: item 3 "matches to the first position she interim likes and stays matched … throughout Phase 1" → µ(a) = p at the start of every later Phase-1 iteration and at the end of Phase 1; reason: the match is formed in the DA step of the iteration of that interview
-- source:
--   arXiv:2602.20358v2, Lemma 13, p. 16 (PDF 16)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 13 (p. 16). Bilaterally ex-ante equivalent, `m ≥ n`, `k` = Algorithm 2's parameter. If
k-eventual-happiness for applicants holds for the run of Algorithm 2, then during Phase 1:
(1) in every iteration every unmatched applicant of `A′` not rejected by all receives an interview
with an unmatched position; (2) no unmatched applicant of `A′` proposes to a position matched at the
start of the iteration; (3) every applicant of `A′` is matched to the first position she interim
likes from that iteration's DA step on, and stays matched to it throughout Phase 1. -/
theorem lemma_13 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m) (hD : Alg2HappyApplicants I ω sel (alg2K n m)) :
    (∀ it ∈ (alg2 I ω sel).phase1.iters, ∀ i ∈ it.pending,
      ∃ j, (i, j) ∈ it.M ∧ partner it.start.μ j = none) ∧
    (∀ e ∈ (alg2 I ω sel).log, e.phase = 1 → e.info.IsProposal → e.info.app ∈ alg2Parallel n m →
      e.before.μ e.info.app = none → ∀ it, (alg2 I ω sel).phase1.iters[e.iter - 1]? = some it →
      partner it.start.μ e.info.pos = none) ∧
    (∀ (t : ℕ) (e : Entry n m) (i : Fin n) (j : Fin m), (alg2 I ω sel).entry t = some e → e.phase = 1 →
      i ∈ alg2Parallel n m → e.info = ⟨i, j, Act.interview⟩ → LikesApp I ω e.after.Z i j →
      (∀ t' < t, ∀ (e' : Entry n m) (j' : Fin m), (alg2 I ω sel).entry t' = some e' →
        e'.info = ⟨i, j', Act.interview⟩ → ¬ LikesApp I ω e'.after.Z i j') →
      (∀ q, e.iter ≤ q → ∀ it, (alg2 I ω sel).phase1.iters[q]? = some it → it.start.μ i = some j) ∧
        (alg2 I ω sel).phase1.final.μ i = some j) := by sorry

end InterviewSched
