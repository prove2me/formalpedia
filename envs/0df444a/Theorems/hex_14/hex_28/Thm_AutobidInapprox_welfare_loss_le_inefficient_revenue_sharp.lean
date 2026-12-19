-- Prove2me | Theorems.hex_14.hex_28.Thm_AutobidInapprox_welfare_loss_le_inefficient_revenue_sharp
-- name    : AutobidInapprox.welfare_loss_le_inefficient_revenue_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:48:47.059471+00:00
-- url     : https://prove2.me/theorems/1428937d-9b84-5529-827f-93231455f3fb
-- title:
--   $\mathrm{OPT}-\mathrm{Wel}\le$ inefficient revenue is sharp as $M\to\infty$
-- statement:
--   This result shows that the inefficient-revenue welfare-loss bound for autobidding equilibria is sharp in the limit of a large multiplier cap.
--
--   Under second-price payments $p_{ij}$, the bound reads
--
--   $$
--   \mathrm{OPT}-\mathrm{Wel}\le\sum_{(i,j)\,:\,v_{ij}<\max_{i'}v_{i'j}}x_{ij}\,p_{ij}.
--   $$
--
--   The right-hand side is the revenue collected on pairs where the winning bidder does not value the item most.
--
--   **Claim.** For every cap $M>1$ there is a valid instance without reserve prices, with two autobidders and two items, and an autobidding equilibrium in which
--
--   1. the inefficient revenue $\sum_{(i,j):v_{ij}<\max_{i'}v_{i'j}}x_{ij}p_{ij}$ equals $1$;
--   2. $\mathrm{OPT}-\mathrm{Wel}=1-\frac1M$.
--
--   As $M\to\infty$ the welfare loss approaches the inefficient revenue, so no constant factor below $1$, uniform in $M$, can be placed in front of the right-hand side.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The inefficient-revenue welfare-loss bound is asymptotically sharp** (Definition 2.1, p. 8,
and the argument of Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of
arXiv:2602.09110v1). For every cap `M > 1` there is a valid no-reserve instance with two
autobidders and two items and an autobidding equilibrium in which the revenue collected on
inefficiently allocated (bidder, item) pairs (pairs where the bidder does not value the item most)
is `1`, while the welfare loss `OPT - Wel` is `1 - 1/M`. Hence the bound
`OPT - Wel ≤ Σ_{i,j : v_{ij} < max_{i'} v_{i'j}} x_{ij} p_{ij}` cannot be improved by any constant
factor smaller than `1` that is uniform in `M`. -/
theorem welfare_loss_le_inefficient_revenue_sharp (M : ℝ) (hM1 : 1 < M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧
      ∑ i, ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.price m i j else 0) = 1 ∧
      I.optAllocWelfare - I.welfare x = 1 - 1 / M := by
  sorry

end AutobidInapprox
