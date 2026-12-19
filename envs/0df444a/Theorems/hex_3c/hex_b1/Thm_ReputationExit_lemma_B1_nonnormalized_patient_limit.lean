-- Prove2me | Theorems.hex_3c.hex_b1.Thm_ReputationExit_lemma_B1_nonnormalized_patient_limit
-- name    : ReputationExit.lemma_B1_nonnormalized_patient_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:18:30.161009+00:00
-- url     : https://prove2.me/theorems/3cb1f4d1-2d32-5ddc-a1e1-e821996786b0
-- title:
--   Finite expected exit time: non-normalized payoffs are continuous at $\delta=1$ and normalized payoffs vanish
-- statement:
--   When exit is fast enough that the expected exit time is finite, the undiscounted non-normalized payoff is a well-defined number. It is the patient limit of the discounted non-normalized payoffs, while the normalized (average) payoffs collapse to zero (Luo, *Reputation in the Shadow of Exit*, Supplemental Appendix B.1, p. 38, and B.3, p. 41).
--
--   **Setting.** Let $f_t\in[0,1]$ be the probability that the game survives period $t$, so that
--   $$
--   g_t=\prod_{s=0}^{t} f_s
--   $$
--   is the probability that play is still running after period $t$. Let $(v_t)_{t\ge0}$ be a bounded sequence of stage payoffs, $|v_t|\le B$, with no sign restriction. Assume that the expected exit time is finite:
--   $$
--   \sum_{t=0}^{\infty} g_t<\infty .
--   $$
--
--   **Statement.**
--
--   1. The undiscounted non-normalized payoff $\sum_{t=0}^\infty v_t\,g_t$ converges absolutely.
--   2. As $\delta\to1^-$, the discounted non-normalized payoff converges to it:
--   $$
--   \lim_{\delta\to1^-}\ \sum_{t=0}^{\infty}\delta^t v_t\, g_t=\sum_{t=0}^{\infty} v_t\, g_t .
--   $$
--   3. The normalized payoffs vanish:
--   $$
--   \lim_{\delta\to1^-}\ (1-\delta)\sum_{t=0}^{\infty}\delta^t v_t\, g_t=0 .
--   $$
--
--   Part 3 is the observation that motivates Section B.1: normalized payoffs cannot distinguish outcomes once exit is likely. Part 2 is what justifies working, as the main text does, with undiscounted non-normalized payoffs. They are the continuous extension of the discounted game's payoffs to $\delta=1$, which is the continuity in the discount rate that Section B.3 uses to transfer results from the undiscounted game.
--
--   **Formalization Note.** The limit $\delta\to1^-$ is taken along the filter `nhdsWithin 1 (Set.Ioo 0 1)`, and infinite sums are Lean's `tsum`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.1 (Non-normalized payoffs), p. 38, paragraph before Lemma B.1; Section B.3, p. 41 (continuity of payoffs in the discount rate)

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
set_option autoImplicit false

namespace ReputationExit

open Filter Set

/-- Luo, arXiv:2404.18884v8, Supplemental Appendix B.1 ("Non-normalized payoffs"), p. 38, paragraph before Lemma B.1, together with the continuity in the discount rate invoked in B.3, p. 41: if the expected exit time Σ_t ∏_{s ≤ t} f_s is finite and payoffs are bounded, the undiscounted non-normalized payoff Σ_t v_t ∏_{s ≤ t} f_s is well defined, it is the limit as δ → 1 of the discounted non-normalized payoffs Σ_t δ^t v_t ∏_{s ≤ t} f_s, and the normalized payoffs (1-δ) Σ_t δ^t v_t ∏_{s ≤ t} f_s vanish. -/
theorem lemma_B1_nonnormalized_patient_limit (f v : ℕ → ℝ) (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∃ B : ℝ, ∀ t, |v t| ≤ B)
    (hexit : Summable (fun t : ℕ => ∏ s ∈ Finset.range (t + 1), f s)) :
    Summable (fun t : ℕ => v t * ∏ s ∈ Finset.range (t + 1), f s) ∧
    Tendsto (fun δ : ℝ ↦ ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (nhdsWithin 1 (Set.Ioo 0 1))
      (nhds (∑' t : ℕ, v t * ∏ s ∈ Finset.range (t + 1), f s)) ∧
    Tendsto (fun δ : ℝ ↦
      (1 - δ) * ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) := by sorry

end ReputationExit
