-- Prove2me | Theorems.hex_1e.hex_5e.Thm_FoundationsRL_TailBounds_ville_finite_horizon
-- name    : FoundationsRL.TailBounds.ville_finite_horizon
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:08:36.6029+00:00
-- url     : https://prove2.me/theorems/1e5e9a05-715c-456f-93b0-3c27c29a0663
-- title:
--   Finite-horizon Ville inequality for nonnegative supermartingales
-- statement:
--   **Finite-horizon Ville inequality.** Let $(\Omega,\mathcal F,\mu)$ be a probability space with a filtration $(\mathcal F_n)_{n\in\mathbb N}$, and let $(M_n)_{n\ge0}$ be a real supermartingale with $M_n\ge0$ everywhere. Then for every horizon $N\in\mathbb N$ and every $c\in\mathbb R$,
--
--   $$c\cdot\mu\Big(\exists\,n\le N:\ M_n\ge c\Big)\;\le\;\mathbb E[M_0].$$
--
--   This is the maximal inequality behind time-uniform concentration bounds: applied to an exponential supermartingale it yields bounds holding simultaneously for all prefixes $T'\le N$ without a union bound over time (as in Lemmas 34–35 of Foster–Rakhlin). For $c\le0$ the inequality is trivial.
--
--   **Formalization Note.** The supermartingale is Mathlib's `Supermartingale` (adapted, integrable, $\mathbb E[M_j\mid\mathcal F_i]\le M_i$ a.s.); probabilities are `μ.real`.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, Appendix A.1, proof of Lemma 34, p. 156 (Ville's inequality, finite horizon); J. Ville, Étude critique de la notion de collectif (1939)

import Mathlib
open MeasureTheory ProbabilityTheory

namespace FoundationsRL.TailBounds

/-- Finite-horizon Ville (maximal) inequality for a nonnegative real supermartingale. -/
theorem ville_finite_horizon {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m) (M : ℕ → Ω → ℝ)
    (hM : Supermartingale M ℱ μ) (hnn : ∀ n ω, 0 ≤ M n ω) (N : ℕ) (c : ℝ) :
    c * μ.real {ω | ∃ n ≤ N, c ≤ M n ω} ≤ ∫ ω, M 0 ω ∂μ := by sorry

end FoundationsRL.TailBounds
