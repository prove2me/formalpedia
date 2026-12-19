-- Prove2me | Theorems.hex_01.hex_d4.Thm_InterviewSched_corollary_39_4
-- name    : InterviewSched.corollary_39_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:28.860409+00:00
-- url     : https://prove2.me/theorems/01d4c91f-efa1-56e1-b732-9213b5daac22
-- title:
--   Corollary 39.4 — Algorithm 2, non-k-bad: Lemma 19's conclusion (a mutually-liking matched position rejects a new applicant without interview).
-- statement:
--   Corollary 39.4 (arXiv:2602.20358v2, p. 42). Bilaterally ex-ante equivalent, `m ≥ n`, realization not k-bad. If the position `p_{j∗}` selected for the unmatched applicant `a_{i∗}` has not interviewed her and is matched to an applicant with whom it interim likes each other, it rejects `a_{i∗}` without an interview (Lemma 19 for Algorithm 2: in Phase 2 as for Algorithm 1; in Phase 1 every pair selected for an interview has an unmatched position).
--
--   Differences from the source:
--   - reading: standing assumptions of Section 4 / Appendix B: bilaterally ex-ante equivalent, m ≥ n → hypotheses BilaterallyExAnteEquiv and n ≤ m; reason: the section preamble states them (p. 16, p. 39)
--   - reading: "k" in a statement about Algorithm 2 → k = alg2K n m = max{⌈10 log₂ n⌉, m − n + 1}, Algorithm 2's line-1 parameter; k-bad and k-eventual-happiness evaluated on Algorithm 2's event log with t₀ = its first Phase-2 event; reason: Section 4.2 (p. 16) and Corollaries 39.x ("for Algorithm 2 rather than for Algorithm 1")
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
--   - encoding: an iteration of Algorithm 2 (parallel interviews, then a DA step) → events of Algorithm 2's log: each interview and each proposal is one event with the states before and after it; "next proposal" = the first later proposal event of that applicant; reason: makes "at that moment" and "next proposal" precise; Phase-2 events are exactly Algorithm 1's iterations
--   - reading: "coincides with Lemma 19, but for Algorithm 2" → Phase-2 events satisfy Lemma 19's conclusion; in Phase 1 every pair selected for an interview has an unmatched position; reason: Phase 1 interviews only unmatched positions (Subroutine 3), so the rejection case cannot arise there
-- source:
--   arXiv:2602.20358v2, Corollary 39.4, p. 42 (PDF 42)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Corollary 39.4 (p. 42). Bilaterally ex-ante equivalent, `m ≥ n`, realization not k-bad. If the
position `p_{j∗}` selected for the unmatched applicant `a_{i∗}` has not interviewed her and is
matched to an applicant with whom it interim likes each other, it rejects `a_{i∗}` without an
interview (Lemma 19 for Algorithm 2: in Phase 2 as for Algorithm 1; in Phase 1 every pair selected
for an interview has an unmatched position). -/
theorem corollary_39_4 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m) (hgood : ¬ Alg2KBad I ω sel (alg2K n m)) :
    (∀ (t : ℕ) (e : Entry n m) (a : Fin n), (alg2 I ω sel).entry t = some e → e.phase = 2 →
      (e.info.app, e.info.pos) ∉ e.before.Z → partner e.before.μ e.info.pos = some a →
      LikeEachOther I ω e.before.Z a e.info.pos → e.info.act = Act.rejectNoInterview) ∧
    (∀ it ∈ (alg2 I ω sel).phase1.iters, ∀ p ∈ it.M, partner it.start.μ p.2 = none) := by sorry

end InterviewSched
