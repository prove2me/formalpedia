-- Prove2me | Theorems.hex_38.hex_cd.Thm_AutobidInapprox_seq_opt_slack_limit
-- name    : AutobidInapprox.seq_opt_slack_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:16:49.999657+00:00
-- url     : https://prove2.me/theorems/38cd5c69-6c2f-5aa9-9f87-807ea2ae7930
-- title:
--   Optimal length-$T$ sequence revenue and welfare are right-continuous in $\beta$ at $0$
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with a nonempty set $N$ of autobidders, nonnegative values $v_{ij}\ge0$ and multiplier cap $M\ge1$. Fix a number of rounds $T\ge1$. For $\beta\ge0$ let $\mathrm{OPT}^{\mathrm{Rev}}_T(\beta)$ and $\mathrm{OPT}^{\mathrm{Wel}}_T(\beta)$ be the largest average revenue and the largest average welfare of a second-price sequence of length $T$ satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1). Then
--
--   $$
--   \lim_{\beta\to0^+}\mathrm{OPT}^{\mathrm{Rev}}_T(\beta)=\mathrm{OPT}^{\mathrm{Rev}}_T(0),\qquad \lim_{\beta\to0^+}\mathrm{OPT}^{\mathrm{Wel}}_T(\beta)=\mathrm{OPT}^{\mathrm{Wel}}_T(0).
--   $$
--
--   So at a fixed horizon, relaxing the time-average RoS constraints by a vanishing slack changes the optimal revenue and the optimal welfare only by a vanishing amount. This makes precise in which sense the benchmarks of Theorems 4.5 and 4.9, stated for "sufficiently small $\beta>0$", approximate the exact ($\beta=0$) benchmarks at any fixed number of rounds.
--
--   **Formalization Note** The limit is taken within $\beta\ge0$ (`𝓝[≥] 0`). The optima are written as `sSup` of the sets of achieved values.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19); the 'sufficiently small β' of Theorem 4.5 (p. 20) and Theorem 4.9 (p. 22)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical Filter Topology

namespace AutobidInapprox
/-- **At a fixed horizon, the optimal sequence values are right-continuous in the slack at `0`**
(Definition 4.1, arXiv:2602.09110v1, pp. 18-19; the "sufficiently small `β`" of Theorems 4.5 and
4.9). On an instance without reserve prices, with at least one autobidder, nonnegative values and cap
`M ≥ 1`, fix `T ≥ 1`. As `β → 0⁺`, the optimal average revenue (resp. welfare) over second-price
sequences of length `T` satisfying the `β`-approximate time-average RoS constraints converges to the
optimal average revenue (resp. welfare) under the exact (`β = 0`) constraints. -/
theorem seq_opt_slack_limit {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) :
    Tendsto (fun β : ℝ => sSup {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x})
        (𝓝[≥] 0) (𝓝 (sSup {r | ∃ m x, I.IsSecondPriceSeq T 0 m x ∧ r = I.seqRevenue T m x})) ∧
      Tendsto (fun β : ℝ => sSup {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x})
        (𝓝[≥] 0) (𝓝 (sSup {w | ∃ m x, I.IsSecondPriceSeq T 0 m x ∧ w = I.seqWelfare T x})) := by
  sorry

end AutobidInapprox
