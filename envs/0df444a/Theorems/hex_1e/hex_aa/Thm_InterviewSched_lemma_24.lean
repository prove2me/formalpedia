-- Prove2me | Theorems.hex_1e.hex_aa.Thm_InterviewSched_lemma_24
-- name    : InterviewSched.lemma_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:17.83243+00:00
-- url     : https://prove2.me/theorems/1eaad82c-7398-5f77-b8ff-7629ff1ec016
-- title:
--   Lemma 24 (corrected: k ≤ m + 1 added) — Under k-eventual-happiness for applicants, before t0 no unmatched applicant interviews at, or proposes to, a matched position.
-- statement:
--   Lemma 24 (arXiv:2602.20358v2, p. 24). Bilaterally ex-ante equivalent, `m ≥ n`, `1 ≤ k ≤ m + 1`. If k-eventual-happiness for applicants holds for the run of Algorithm 1, then before `t₀ = t^k_0` (every iteration if `t₀` is undefined) an unmatched applicant never interviews with or proposes to a matched position.
--
--   Differences from the source:
--   - reading: standing assumptions of Section A.3: bilaterally ex-ante equivalent, m ≥ n; k ∈ ℕ → hypotheses BilaterallyExAnteEquiv, n ≤ m, 1 ≤ k; reason: the section preamble (p. 23) states them; k = 0 makes Definition 3.2 unsatisfiable at t = 0
--   - reading: "before time t₀" / "until iteration t₀" / "from t₀ onward" → BeforeT0: iterations t < t₀ (every iteration if t₀ is undefined); FromT0: iterations t ≥ t₀; reason: Definition 3.3 (t₀ undefined when never reached) and the split Y = Y₁ + Y₂ in the proof of Lemma 36
--   - correction: k ∈ ℕ arbitrary (no upper bound on k) → hypothesis k ≤ m + 1; reason: for k ≥ m + 2 the transition point is never reached (Definition 3.3: "if k > m … this point is never reached") and k-eventual-happiness holds vacuously, so "before t₀" is the whole run and the printed claim fails: n = m = 2, k = 4: v(a1,p1) > V, v(a2,p2) < V, u(p1,a1) < U; a1 is matched to p1 in iteration 2, a2 interviews p2 in iteration 3 and the matched p1 in iteration 4 (DISPROOF.md §4); k ≤ m + 1 excludes exactly these k (k = m + 1 gives t₀ = 1); the proofs use "at least k unmatched positions before t₀" and Lemma 32 (k ≤ m)
-- source:
--   arXiv:2602.20358v2, Lemma 24, p. 24 (PDF 24)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 24 (p. 24), corrected. Bilaterally ex-ante equivalent, `m ≥ n`, `1 ≤ k ≤ m + 1`. If k-eventual-happiness for
applicants holds for the run of Algorithm 1, then before `t₀ = t^k_0` (every iteration if `t₀` is
undefined) an unmatched applicant never interviews with or proposes to a matched position. -/
theorem lemma_24 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m + 1) (ω : ValueTable n m) (hD : Alg1HappyApplicants I ω k) :
    ∀ t (e : StepInfo n m), alg1Info I ω t = some e → BeforeT0 (alg1T0 I ω k) t →
      (e.act = Act.interview ∨ e.IsProposal) → partner (alg1Trace I ω (t - 1)).μ e.pos = none := by sorry

end InterviewSched
