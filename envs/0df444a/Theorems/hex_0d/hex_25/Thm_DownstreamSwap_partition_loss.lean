-- Prove2me | Theorems.hex_0d.hex_25.Thm_DownstreamSwap_partition_loss
-- name    : DownstreamSwap.partition_loss
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:17:39.001305+00:00
-- url     : https://prove2.me/theorems/0d2583de-dbd5-5591-9b4a-3e79114bb85a
-- title:
--   Total partition bias as a maximum over signed coordinate losses
-- statement:
--   Let $P$ be a finite forecast set in positive dimension $d$, let $\rho:P\to[k]$ be a partition, and consider any transcript whose forecasts lie in $P$. With $a_t=\rho(\hat y_t)$, a real threshold $B$ satisfies
--   $$
--   \beta_{\pi_T}(\rho)\le B\quad\Longleftrightarrow\quad
--   \forall I\in[d]^k,\ \forall s\in\{-1,1\}^k,\quad
--   \sum_t s_{a_t}(y_t-\hat y_t)_{I_{a_t}}\le B.
--   $$
--   Thus a family of scalar loss objectives suffices to control the sum of the sup norms of the cell biases.
-- source:
--   Rivkin et al., https://arxiv.org/pdf/2606.29533v1, Section 3.3, pp. 14–15, Equation (1) and the maximum identity immediately following it.

import Definitions.hex_d5.hex_16.Def_DownstreamSwap_Partitions

namespace DownstreamSwap

theorem partition_loss {d k T : ℕ} [NeZero d] {P : Finset (Fin d → ℝ)}
    (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ)) (hp : ∀ t, (π t).1 ∈ P)
    (ρ : P → Fin k) (B : ℝ) :
    totalBias π ρ ≤ B ↔
      ∀ (I : Fin k → Fin d) (s : Fin k → Bool),
        (∑ t, let a := ρ ⟨(π t).1, hp t⟩
              (if s a then (1:ℝ) else -1) * ((π t).2 (I a) - (π t).1 (I a))) ≤ B := by sorry

end DownstreamSwap
