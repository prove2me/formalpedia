-- Prove2me | Theorems.hex_26.hex_c7.Thm_TemporalVoter_Supplement_regular_ring_survival
-- name    : TemporalVoter.Supplement.regular_ring_survival
-- status  : Proved
-- author  : @holgerdell
-- created : 2026-12-04T11:49:47.344571+00:00
-- url     : https://prove2.me/theorems/26c74501-c0eb-565f-9455-2ec1d26cbabd
-- title:
--   Conductance and survival of the regular clique ring
-- statement:
--   There is a positive integer $\Gamma$ with the following property. Let $k$ be a positive integer and let $z\ge 20$ be even. Suppose $10\Gamma k\log z\le 4z$.
--
--   There is a temporal graph on $kz$ vertices, regular of degree $2k-1$ in every snapshot. For every set $S$ of positive volume at most half the total volume and every interval $I$ of $12z$ consecutive steps, its mean set conductance satisfies
--   $$\frac{1}{12z}\sum_{t\in I}\phi^t(S)\ge\frac{1}{12z}.$$
--
--   There is a two-opinion initial state for which the standard synchronous lazy voter model on this graph has probability at least $1/2$ of avoiding consensus through time $z^3/13$.
--
--   This combines the window conductance and absorption estimates of the alternating clique construction with the block length set to $4z$. The survival horizon is rounded down through the inequality on integer times.
-- source:
--   Rocha Avila, Dell, and Lapinskas, Temporal Conductance and Bounds on the Voter Model for Dynamic Networks, arXiv:2606.13374v2, §4, Lemmas 4.4 and 4.6, https://arxiv.org/html/2606.13374v2#S4

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_af.hex_0f.Def_TemporalVoter_voterLaw
import Definitions.hex_49.hex_a9.Def_TemporalVoter_Supplement_windowAvgCond

open scoped ENNReal

namespace TemporalVoter.Supplement

theorem regular_ring_survival : ∃ Γ : ℕ, 0 < Γ ∧
    ∀ k z : ℕ, 0 < k → 2 ∣ z → 20 ≤ z →
      (10 : ℝ) * Γ * k * Real.log (z : ℝ) ≤ 4 * z →
      ∃ T : TemporalGraph (Fin (k * z)),
        (∀ v, T.d v = 2 * k - 1) ∧ windowAvgCond T (12 * z) (1 / (12 * (z : ℝ))) ∧
        ∃ σ₀ : Fin (k * z) → Fin 2, (1 / 2 : ℝ≥0∞) ≤ voterLaw T 2 σ₀
          {ω | ∀ t : ℕ, (t : ℝ) ≤ (z : ℝ) ^ 3 / 13 → ¬ IsConsensus (ω t)} := by sorry

end TemporalVoter.Supplement
