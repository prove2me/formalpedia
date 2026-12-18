-- Prove2me | Theorems.hex_04.hex_3f.Thm_SmallBufferQueues_bounded_drift_moment
-- name    : SmallBufferQueues.bounded_drift_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:53:35.440216+00:00
-- url     : https://prove2.me/theorems/043f63c9-e4a1-5ec3-9473-cc6ac5402e4d
-- title:
--   Bounded jumps and negative conditional drift bound the first moment
-- statement:
--   Let $X_k$ be a nonnegative adapted real process on a probability space. Suppose $B,\alpha>0$, the process satisfies $X_k\le A+kB$ pointwise, and every increment has absolute value at most $B$. Suppose also that on $X_k\ge\beta$ the conditional mean increment given the history is at most $-\alpha$. Then
--   $$
--   \sup_k\mathbb E[X_k]<\infty.
--   $$
--
--   This bounded-increment case suffices for the period-sampled queue potential in Theorem 1.
-- source:
--   Abel et al., https://arxiv.org/pdf/2502.08898v2, Theorem 2 p. 5 and bounded-increment application p. 7. First-moment specialization with a bounded initial state.

import Mathlib

open MeasureTheory ProbabilityTheory Real

theorem SmallBufferQueues.bounded_drift_moment {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (had : StronglyAdapted ℱ X) (hnn : ∀ k ω, 0 ≤ X k ω)
    (A B α β : ℝ) (hB : 0 < B) (hα : 0 < α)
    (hbound : ∀ k ω, X k ω ≤ A + k * B)
    (hjump : ∀ k ω, |X (k+1) ω - X k ω| ≤ B)
    (hneg : ∀ k, ∀ᵐ ω ∂μ, β ≤ X k ω → (μ[fun v => X (k+1) v - X k v | ℱ k]) ω ≤ -α) :
    ∃ M : ℝ, ∀ k, ∫ ω, X k ω ∂μ ≤ M := by sorry
