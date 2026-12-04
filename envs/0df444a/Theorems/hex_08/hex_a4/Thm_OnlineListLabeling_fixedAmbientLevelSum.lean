-- Prove2me | Theorems.hex_08.hex_a4.Thm_OnlineListLabeling_fixedAmbientLevelSum
-- name    : OnlineListLabeling.fixedAmbientLevelSum
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T01:03:14.64677+00:00
-- url     : https://prove2.me/theorems/08a4f92f-e281-562b-93e9-9427b719cd18
-- title:
--   Expected movement charged to levels of the fixed-reference Zeno tree
-- statement:
--   Let $K=k+1\ge 32$ be the fixed reference count. Assume the ambient slack $\eta$ satisfies $0<\eta<1$ and $\eta K>2$, and that the ambient capacity is at least $(1+\eta)K$. Couple the canonical $K$-item layout with the $(K-1)$-item layout by deleting a uniformly random rank and retaining the reference count and surviving priorities.
--
--   The expected number of survivors that move is at most an absolute constant times $\sqrt{\log_2 K}$ times the sum over depths of the expected weighted inverse margins of the larger tree. At depth $i$ each margin is weighted by $2^{-i}$. The sum uses depths through $\lfloor\log_2 K\rfloor+1$.
-- source:
--   Correction to Bender et al., https://arxiv.org/pdf/2203.02763#page=15 (Theorem 14), using Lemma 6 on PDF page 11.

import Definitions.hex_f7.hex_96.Def_OnlineListLabeling_FixedOccupancyZeno

namespace OnlineListLabeling

theorem fixedAmbientLevelSum :
    ∃ D : ℝ, 0 < D ∧
      ∀ (M k : ℕ) (η : ℝ), 32 ≤ k + 1 → 0 < η → η < 1 → 2 < η * (k + 1 : ℕ) →
        (1 + η) * (k + 1 : ℕ) ≤ M →
        mean (fixedAmbientEditCost M k η) ≤ 1 + D * Real.sqrt (logCost (k + 1)) *
          ∑ i ∈ Finset.range (Nat.log2 (k + 1) + 2),
            mean (fun t : PriorityTable M (k + 1) =>
              (((zenoTree M (k + 1) η t.priority).levelNodes i).map
                fun s => (s.slack (k + 1) η)⁻¹).sum / (2 : ℝ) ^ i) := by sorry

end OnlineListLabeling
