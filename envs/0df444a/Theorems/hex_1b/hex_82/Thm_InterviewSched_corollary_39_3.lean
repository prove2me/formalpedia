-- Prove2me | Theorems.hex_1b.hex_82.Thm_InterviewSched_corollary_39_3
-- name    : InterviewSched.corollary_39_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:26.662645+00:00
-- url     : https://prove2.me/theorems/1b82a22b-5620-5df0-aab5-511b8b07e427
-- title:
--   Corollary 39.3 — Non-k-bad ⇒ Algorithm 2 never enters Phase 3.
-- statement:
--   Corollary 39.3 (arXiv:2602.20358v2, p. 42). Bilaterally ex-ante equivalent, `m ≥ n`. If the realization is not k-bad, Algorithm 2 does not reach Phase 3.
--
--   Differences from the source:
--   - reading: standing assumptions of Section 4 / Appendix B: bilaterally ex-ante equivalent, m ≥ n → hypotheses BilaterallyExAnteEquiv and n ≤ m; reason: the section preamble states them (p. 16, p. 39)
--   - reading: "k" in a statement about Algorithm 2 → k = alg2K n m = max{⌈10 log₂ n⌉, m − n + 1}, Algorithm 2's line-1 parameter; k-bad and k-eventual-happiness evaluated on Algorithm 2's event log with t₀ = its first Phase-2 event; reason: Section 4.2 (p. 16) and Corollaries 39.x ("for Algorithm 2 rather than for Algorithm 1")
--   - reading: "let M be a maximum matching in Γ" (Subroutine 3) → the statement holds for every selector that returns a maximum-cardinality matching of Γ as a function of the current state; reason: the paper leaves the choice free; a statement for all choices specializes to any fixed one
-- source:
--   arXiv:2602.20358v2, Corollary 39.3, p. 42 (PDF 42)

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Corollary 39.3 (p. 42). Bilaterally ex-ante equivalent, `m ≥ n`. If the realization is not
k-bad, Algorithm 2 does not reach Phase 3. -/
theorem corollary_39_3 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m) (hgood : ¬ Alg2KBad I ω sel (alg2K n m)) :
    ¬ (alg2 I ω sel).ReachedPhase3 := by sorry

end InterviewSched
