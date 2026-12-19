-- Prove2me | Theorems.hex_45.hex_34.Thm_ChoresWMMS_ELB_theorem_5_2
-- name    : ChoresWMMS.ELB.theorem_5_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:05:18.992041+00:00
-- url     : https://prove2.me/theorems/4534ff90-5714-56bc-a07d-52e5155f696e
-- title:
--   Theorem 5.2: $(1+\frac1t)^{t-3}\frac{K}{K+t-1}\le\gamma(I_{t,K})\le(1+\frac1t)^{t-1}$
-- statement:
--   This is Theorem 5.2 of Nguyen, Elbassioni and Rothe, stated for the instance family $I_{t,K}$ (platform definition `ChoresWMMS_ELowerBound`).
--
--   Let $t\ge4$ and $K\ge t+1$ be integers, $g=1+\frac1t$, and let
--   $$
--   \gamma(I)=\inf\{\beta : I \text{ admits a } \beta\text{-WMMS allocation}\}
--   $$
--   be the optimal WMMS approximation ratio of an instance $I$. The instance $I_{t,K}$ has $K$ groups of agents and $K$ blocks of chores. Group and block $a$ ($0\le a<K$) each have $2^a$ members. The following hold:
--
--   1. $I_{t,K}$ has $2^K-1$ agents and $2^K-1$ chores;
--   2. all weights are positive and all costs are nonnegative (a valid instance);
--   3. all costs are strictly positive;
--   4. the costs are identically ordered: every agent finds a chore of a later block no more costly than a chore of an earlier block;
--   5. the optimal ratio satisfies eq. (22):
--   $$
--   \Big(1+\frac1t\Big)^{t-3}\frac{K}{K+t-1}\ \le\ \gamma(I_{t,K})\ \le\ \Big(1+\frac1t\Big)^{t-1}.
--   $$
--
--   Taking $K=t^2$, both ends of (22) tend to $e$. This yields the existential lower bound $e$ for WMMS approximation of chores (Theorem 5.1). The upper bound shows the construction cannot give more than $e$.
--
--   **Formalization Note** $\gamma$ is the infimum of the set of real $\beta$ for which some allocation is $\beta$-WMMS. The set is nonempty and bounded below, so the infimum is a genuine bound in both directions.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 5, Theorem 5.2, eq. (22), p. 11 (proof in Section 5.3, pp. 13-14).

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

theorem theorem_5_2 (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] (hK : t + 1 ≤ K) :
    Fintype.card (Node K) = 2 ^ K - 1 ∧
    (inst t K).Valid ∧
    (∀ x h : Node K, 0 < (inst t K).v x h) ∧
    (∀ x h h' : Node K, (h.1 : ℕ) ≤ (h'.1 : ℕ) → (inst t K).v x h' ≤ (inst t K).v x h) ∧
    q t * K / (K + t - 1) ≤ sInf {β : ℝ | ∃ A : Node K → Node K, IsApproxWMMS (inst t K) β A} ∧
    sInf {β : ℝ | ∃ A : Node K → Node K, IsApproxWMMS (inst t K) β A} ≤ g t ^ (t - 1) := by sorry

end ChoresWMMS.ELB
