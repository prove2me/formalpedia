-- Prove2me | Theorems.hex_35.hex_4b.Thm_InterviewSched_lemma_28
-- name    : InterviewSched.lemma_28
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:04.082865+00:00
-- url     : https://prove2.me/theorems/354b4d89-d3db-54a3-9eba-7d9c444d3dde
-- title:
--   Lemma 28 — Non-k-bad: a mutually-liking interview at t is followed by a tentative match at t + 1 that lasts to the end.
-- statement:
--   Lemma 28 (arXiv:2602.20358v2, p. 28). Bilaterally ex-ante equivalent, `n ≤ m < n + k − 1`, realization not k-bad. If `a_i` and `p_j` interview in iteration `t ∈ [T]` and interim like each other, they are tentatively matched after iteration `t + 1` and remain matched until the end (output included).
--
--   Differences from the source:
--   - reading: the after-t₀ analysis "assume[s] that n + k − 1 > m" (Remark, p. 25) and m ≥ n (Section A.3) → hypotheses n ≤ m, m + 1 < n + k and 1 ≤ k; reason: standing assumptions of Section A.3.3 copied into the statement, not new premises; k ∈ ℕ with the paper's k ≥ 1
--   - reading: "remain matched until the end of the execution" → µ(a_i) = p_j in every state after iteration t + 1 and in the output; reason: the output is the final state
-- source:
--   arXiv:2602.20358v2, Lemma 28, p. 28 (PDF 28)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 28 (p. 28). Bilaterally ex-ante equivalent, `n ≤ m < n + k − 1`, realization not k-bad.
If `a_i` and `p_j` interview in iteration `t ∈ [T]` and interim like each other, they are
tentatively matched after iteration `t + 1` and remain matched until the end (output included). -/
theorem lemma_28 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (hmk : m + 1 < n + k) (ω : ValueTable n m) (hgood : ¬ Alg1KBad I ω k) :
    ∀ t (i : Fin n) (j : Fin m), 1 ≤ t → t ≤ alg1T I ω → Alg1InterviewAt I ω t i j →
      LikeEachOther I ω (alg1Trace I ω t).Z i j →
      (∀ s, t + 1 ≤ s → (alg1Trace I ω s).μ i = some j) ∧ (alg1 I ω).μ i = some j := by sorry

end InterviewSched
