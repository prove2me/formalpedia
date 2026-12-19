-- Prove2me | Theorems.hex_20.hex_9e.Thm_AutobidInapprox_proposition_2_4_existence
-- name    : AutobidInapprox.proposition_2_4_existence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:33:34.682547+00:00
-- url     : https://prove2.me/theorems/209e0ad4-0046-5d74-99a7-4eaf84bfb471
-- title:
--   Proposition 2.4 (existence): every autobidding instance has an autobidding equilibrium
-- statement:
--   This is the existence half of Proposition 2.4 (Filos-Ratsikas et al. 2024; Li and Tang 2024): autobidding equilibria always exist.
--
--   **Setting.** Consider $n$ autobidders and $k$ items, each item sold in a separate second-price auction. Autobidder $i$ values item $j$ at $v_{ij} \ge 0$, and multipliers are capped at $M \ge 1$. There are no reserve prices. Autobidder $i$ with multiplier $m_i$ bids $m_i v_{ij}$ on item $j$, and a winner of item $j$ pays per unit the highest competing bid
--   $$
--   p_{ij} = \max_{i' \ne i} m_{i'} v_{i'j} .
--   $$
--
--   **Statement.** There exist multipliers $\boldsymbol m \in [1, M]^n$ and an allocation $\boldsymbol x \in [0,1]^{n \times k}$ forming an autobidding equilibrium (Definition 2.1):
--
--   1. $x_{ij} > 0$ only if $m_i v_{ij} = \max_{i'} m_{i'} v_{i'j}$;
--   2. every item is fully allocated, $\sum_i x_{ij} = 1$;
--   3. every autobidder satisfies its return-on-spend constraint
--   $$
--   \sum_j x_{ij}\, p_{ij} \;\le\; \sum_j x_{ij}\, v_{ij} ;
--   $$
--   4. maximal pacing: if $m_i < M$, the RoS constraint of $i$ is tight.
--
--   **Role.** The paper takes existence for granted: every hardness result in it concerns *which* equilibrium can be computed, never *whether* one exists. Footnote 5 notes that equilibria may require irrational multipliers, so existence does not come from a finite search.
--
--   **Formalization Note.** The statement is `∃ m x, I.IsEquilibrium m x` for an instance `I` with `I.Valid` (nonnegative values, `M ≥ 1`) and `I.NoReserve`. The case of no autobidders is included; there the equilibrium conditions are vacuous.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Proposition 2.4 (p. 8) and Definition 2.1 (p. 8); originally Filos-Ratsikas et al. 2024 and Li and Tang 2024

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

namespace AutobidInapprox

/-- **Proposition 2.4, existence part** (arXiv:2602.09110v1, p. 8; Filos-Ratsikas et al. 2024,
Li and Tang 2024). Every instance of parallel second-price auctions without reserve prices, with
nonnegative values and multiplier cap `M ≥ 1`, has an autobidding equilibrium (Definition 2.1). -/
theorem proposition_2_4_existence {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) : ∃ (m : N → ℝ) (x : N → S → ℝ), I.IsEquilibrium m x := by
  sorry

end AutobidInapprox
