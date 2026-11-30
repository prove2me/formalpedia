-- Prove2me | Theorems.hex_35.hex_de.Thm_FoundationsRL_PosteriorSampling_sq_mean_gap_le_rewardInfoGain
-- name    : FoundationsRL.PosteriorSampling.sq_mean_gap_le_rewardInfoGain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:55.83283+00:00
-- url     : https://prove2.me/theorems/35de4a56-f658-401a-a8f3-4c51f785db6f
-- title:
--   Pinsker step of (2.33): squared mean gap at most the reward information
-- statement:
--   Assume rewards lie in $[0,1]$ almost surely and $\pi$ is posterior sampling. For every round $t<T$ and almost every history,
--
--   $$\mathbb E_{\pi^t,\pi^\star\sim p^t}\big[(\bar f^t_{\pi^\star}(\pi^t)-\bar f^t(\pi^t))^2\big]\le\mathbb E_{t-1}\big[D_{\mathsf{KL}}(P_{r^t\mid\pi^\star,\pi^t,H^{t-1}}\,\|\,P_{r^t\mid\pi^t,H^{t-1}})\big].$$
--
--   This is the first inequality of (2.33): $\bar f^t_{\pi^\star}(\pi^t)$ and $\bar f^t(\pi^t)$ are the means of the two reward laws, and Pinsker's inequality for $[0,1]$-valued rewards bounds the squared difference of means by the divergence.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §2.6, pp. 35–36 (proof of Proposition 6)

import Mathlib
import Definitions.hex_86.hex_88.Def_FoundationsRL_PosteriorSampling_IsPosteriorSampling
import Definitions.hex_67.hex_a5.Def_FoundationsRL_PosteriorSampling_infoGain

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory
open scoped ENNReal

namespace FoundationsRL.PosteriorSampling

theorem sq_mean_gap_le_rewardInfoGain {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (hμ : RewardsInUnitInterval μ) (π : BanditPolicy A) (T : ℕ)
    (hπ : IsPosteriorSampling μ sel π T) (t : ℕ) (ht : t < T) :
    ∀ᵐ h ∂histLaw μ π t,
      ENNReal.ofReal (∑ a, ∑ a', (π.select t h {a}).toReal * (π.select t h {a'}).toReal *
          (postMeanGiven μ sel π t h a' a - postMean μ sel π t h a) ^ 2) ≤
        rewardInfoGain μ sel π t h := by sorry

end FoundationsRL.PosteriorSampling
