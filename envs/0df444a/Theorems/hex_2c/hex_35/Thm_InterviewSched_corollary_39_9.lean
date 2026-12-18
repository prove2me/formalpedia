-- Prove2me | Theorems.hex_2c.hex_35.Thm_InterviewSched_corollary_39_9
-- name    : InterviewSched.corollary_39_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:58.791254+00:00
-- url     : https://prove2.me/theorems/2c351ae4-8f35-5b96-9435-2d8c8dd69188
-- title:
--   Corollary 39.9 — Algorithm 2, non-k-bad: before t0 (i.e. in Phase 1) every proposal is to a position the proposer interim likes.
-- statement:
--   Corollary 39.9 (arXiv:2602.20358v2, p. 43). Bilaterally ex-ante equivalent, `m ≥ n`, realization not k-bad. Before `t₀` (Algorithm 2's first Phase-2 event), an unmatched applicant never proposes to a position she does not interim like (Lemma 25 for Algorithm 2).
--
--   Differences from the source:
--   - reading: standing assumptions of Section 4 / Appendix B: bilaterally ex-ante equivalent, m ≥ n → hypotheses BilaterallyExAnteEquiv and n ≤ m; reason: the section preamble states them (p. 16, p. 39)
--   - reading: "k" in a statement about Algorithm 2 → k = alg2K n m = max{⌈10 log₂ n⌉, m − n + 1}, Algorithm 2's line-1 parameter; k-bad and k-eventual-happiness evaluated on Algorithm 2's event log with t₀ = its first Phase-2 event; reason: Section 4.2 (p. 16) and Corollaries 39.x ("for Algorithm 2 rather than for Algorithm 1")
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
--   - encoding: an iteration of Algorithm 2 (parallel interviews, then a DA step) → events of Algorithm 2's log: each interview and each proposal is one event with the states before and after it; "next proposal" = the first later proposal event of that applicant; reason: makes "at that moment" and "next proposal" precise; Phase-2 events are exactly Algorithm 1's iterations
--   - reading: "before time t₀" / "until iteration t₀" / "from t₀ onward" → BeforeT0: iterations t < t₀ (every iteration if t₀ is undefined); FromT0: iterations t ≥ t₀; reason: Definition 3.3 (t₀ undefined when never reached) and the split Y = Y₁ + Y₂ in the proof of Lemma 36
-- source:
--   arXiv:2602.20358v2, Corollary 39.9, p. 43 (PDF 43)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Corollary 39.9 (p. 43). Bilaterally ex-ante equivalent, `m ≥ n`, realization not k-bad. Before
`t₀` (Algorithm 2's first Phase-2 event), an unmatched applicant never proposes to a position she
does not interim like (Lemma 25 for Algorithm 2). -/
theorem corollary_39_9 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m) (hgood : ¬ Alg2KBad I ω sel (alg2K n m)) :
    ∀ (t : ℕ) (e : Entry n m), (alg2 I ω sel).entry t = some e → BeforeT0 (alg2 I ω sel).t0 t →
      e.info.IsProposal → e.before.μ e.info.app = none →
      LikesApp I ω e.before.Z e.info.app e.info.pos := by sorry

end InterviewSched
