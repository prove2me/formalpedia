-- Prove2me | Theorems.hex_3f.hex_66.Thm_FoundationsRL_EluderUCB_reward_hoeffding_step
-- name    : FoundationsRL.EluderUCB.reward_hoeffding_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:30:55.652807+00:00
-- url     : https://prove2.me/theorems/3f66b134-6a1e-4d91-873d-574702657c39
-- title:
--   Conditional Hoeffding step for structured-bandit rewards
-- statement:
--   Consider the structured bandit protocol: on round $t\in[T]$ a decision $\pi^t$ is chosen and a reward $r^t$ is observed, and given the past $\mathcal H_{t-1}$ and $\pi^t$ the reward has law $M^\star(\cdot\mid\pi^t)$, supported on $[0,1]$ and with mean $f^\star(\pi^t)$. Write $\mathcal G_t=\mathcal H_{t-1}\vee\sigma(\pi^t)$ for the information just before the reward of round $t$, and assume $f^\star$ is measurable.
--
--   For a round $t\in[T]$, every $\mathcal G_t$-measurable $G:\Omega\to[0,\infty]$ and every $\mathcal G_t$-measurable real $b$,
--   $$\mathbb E\Bigl[G\,\exp\Bigl(b\,\bigl(r^t-f^\star(\pi^t)\bigr)-\frac{b^2}{8}\Bigr)\Bigr]\le\mathbb E[G].$$
--
--   This is Hoeffding's lemma applied conditionally on $\mathcal G_t$: the reward lies in an interval of length one and has conditional mean $f^\star(\pi^t)$, while $b$ is known before the reward is revealed. It is the one-step estimate behind every exponential supermartingale built from square-loss differences in the analysis of least-squares confidence sets.
--
--   **Formalization Note.** The conditional law is given on measurable sets through the hypothesis `IsStructuredBanditProcess`; the expectations are lower Lebesgue integrals, so no integrability is assumed.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, Assumption 4 (4.1)-(4.2), p. 57, and the proof of Lemma 10, p. 41 (Hoeffding's lemma applied to the reward given the history and the decision).

import Mathlib
import Definitions.hex_ca.hex_f4.Def_FoundationsRL_EluderUCB_meanReward
import Definitions.hex_6d.hex_1f.Def_FoundationsRL_EluderUCB_IsStructuredBanditProcess

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FoundationsRL.EluderUCB

theorem reward_hoeffding_step {Ω Act : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Act]
    (P : Measure Ω) [IsProbabilityMeasure P] (𝓗 : Filtration ℕ mΩ)
    (M : Kernel Act ℝ) [IsMarkovKernel M] (hM : ∀ p, M p (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmeas : Measurable (meanReward M)) (T : ℕ)
    (π : ℕ → Ω → Act) (r : ℕ → Ω → ℝ) (hproc : IsStructuredBanditProcess P 𝓗 M T π r)
    (t : ℕ) (ht : t ∈ Finset.Icc 1 T)
    (G : Ω → ℝ≥0∞) (hG : Measurable[preRewardSigma 𝓗 π t] G)
    (b : Ω → ℝ) (hb : Measurable[preRewardSigma 𝓗 π t] b) :
    ∫⁻ ω, G ω * ENNReal.ofReal
        (Real.exp (b ω * (r t ω - meanReward M (π t ω)) - b ω ^ 2 / 8)) ∂P ≤
      ∫⁻ ω, G ω ∂P := by sorry

end FoundationsRL.EluderUCB
