-- Prove2me | Theorems.hex_0d.hex_12.Thm_FoundationsRL_LSVI_conc_event_prob
-- name    : FoundationsRL.LSVI.conc_event_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:58.728259+00:00
-- url     : https://prove2.me/theorems/0d127bd3-406b-4d4c-980b-1d11502809fc
-- title:
--   Uniform martingale concentration over the class (7.10)
-- statement:
--   The uniform concentration event of the regression step holds with high probability.
--
--   There is an absolute constant $K>0$ such that the following holds. Let $M$ be a low-rank MDP, $HT\ge2$, $\delta\in(0,1)$, $c\ge1$, and let a run of LSVI-UCB (with any inputs) be given. Put $L=\log(HT/\delta)$. Then the concentration event (see the definition `FoundationsRL_LSVI_Aux`) with $R_c=c\,d^2L$ and $B=K(1+\log(1+c))\,d^2L$ fails with probability at most $\delta/2$:
--   $$\mu\big(\neg\,\mathrm{ConcEvent}(c\,d^2L,\;K(1+\log(1+c))d^2L)\big)\le\delta/2.$$
--
--   This is the martingale, uniform-over-(7.10) replacement of Lemma 26 needed for Lemma 27, whose design points are collected adaptively.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §7.2.2, pp. 134–137

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux

open MeasureTheory ProbabilityTheory

namespace FoundationsRL.LSVI

universe u v w

theorem conc_event_prob : ∃ K : ℝ, 0 < K ∧
    ∀ {S : Type u} {A : Type v} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
      (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (R ρ δ c : ℝ)
      {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (st : ℕ → ℕ → Ω → S) (rw : ℕ → ℕ → Ω → ℝ)
      (θhat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → Ω → A),
      IsLowRank M H ϕ → 2 ≤ H * T → 0 < δ → δ < 1 → 1 ≤ c →
      IsLSVIUCBRun M ϕ R ρ H T μ 𝓕 st rw θhat pol →
      μ {ω | ¬ ConcEvent M ϕ H T (fun j k => st j k ω) (fun j k => rw j k ω)
          (fun j k => pol j k (st j k ω) ω) (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ))
          (K * (1 + Real.log (1 + c)) * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ))}
        ≤ ENNReal.ofReal (δ / 2) := by
  sorry

end FoundationsRL.LSVI
