-- Prove2me | Theorems.hex_2a.hex_f3.Thm_DownstreamSwap_partition_bias_forecaster
-- name    : DownstreamSwap.partition_bias_forecaster
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:14:14.01+00:00
-- url     : https://prove2.me/theorems/2af393a4-bcf3-55a3-aa40-7bfb7e02055b
-- title:
--   Uniform control of total bias over realizable partitions
-- statement:
--   Let $C$ be a nonempty compact convex subset of the $d$-dimensional unit cube. For positive integers $d,k,T$, one can choose a finite forecast set $P\subset C$ and a forecaster such that, against every adaptive randomized adversary in $C$, with probability at least $1-T^{-2d}$ all forecasts lie in $P$, all outcomes lie in $C$, and
--   $$
--   \max_{\rho\in D_k(P)}\sum_{j=1}^k\beta_{\pi_T}(\rho^{-1}(j))\le b d\sqrt{kT\ln T}.
--   $$
--   Here $D_k(P)$ consists of the partitions of $P$ induced by best response to an affine utility with $k$ actions, and $b>0$ is universal. This simultaneous bias bound is the probabilistic input to the downstream swap regret estimate.
-- source:
--   Rivkin et al., https://arxiv.org/pdf/2606.29533v1, Sections 3.1 and 3.4, pp. 13–15, high-probability partition-bias inequality and logarithmic dimension estimate before the conclusion of Theorem 5.

import Definitions.hex_d5.hex_16.Def_DownstreamSwap_Partitions
import Definitions.hex_dc.hex_19.Def_DownstreamSwap_Protocol

namespace DownstreamSwap

theorem partition_bias_forecaster :
    ∃ b : ℝ, 0 < b ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (k : ℕ) [NeZero k] (T : ℕ), 1 ≤ T →
      ∀ C : Set (Fin d → ℝ), C.Nonempty → Convex ℝ C → IsCompact C → C ⊆ cube d →
      ∃ P : Finset (Fin d → ℝ), (↑P : Set _) ⊆ C ∧
      ∃ F : Strategy d, IsStrategyIn C F ∧ ∀ A : Strategy d, IsStrategyIn C A →
        law F A T {π | ¬ ((∀ t, (π t).1 ∈ P ∧ (π t).2 ∈ C) ∧
          ∀ ρ ∈ realizablePartitions C P k, totalBias π ρ ≤
            b * d * Real.sqrt (k * T * Real.log T))} ≤
          ENNReal.ofReal (1 / (T : ℝ) ^ (2 * d)) := by sorry

end DownstreamSwap
