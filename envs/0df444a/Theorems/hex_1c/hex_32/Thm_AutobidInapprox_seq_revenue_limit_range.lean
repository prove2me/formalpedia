-- Prove2me | Theorems.hex_1c.hex_32.Thm_AutobidInapprox_seq_revenue_limit_range
-- name    : AutobidInapprox.seq_revenue_limit_range
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:39:09.155533+00:00
-- url     : https://prove2.me/theorems/1c321720-ae2c-5852-a03e-b558dc8f9b24
-- title:
--   Long-horizon revenue of second-price sequences: limits, welfare bound, and equilibrium range
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with at least one autobidder, nonnegative values and multiplier cap $M\ge1$, and fix a slack $\beta\ge0$. For $T\ge1$ consider all second-price sequences of length $T$ satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1), with average revenue $\overline{\mathrm{Rev}}_T$ and average welfare $\overline{\mathrm{Wel}}_T$. Then there are real numbers $R_{\min},R_{\max},W_{\max}$ such that, as $T\to\infty$,
--
--   $$
--   \inf\overline{\mathrm{Rev}}_T\to R_{\min},\qquad \sup\overline{\mathrm{Rev}}_T\to R_{\max},\qquad \sup\overline{\mathrm{Wel}}_T\to W_{\max},
--   $$
--
--   and moreover
--
--   1. $R_{\min}\le R_{\max}$;
--   2. $R_{\max}\le W_{\max}+|N|\beta$;
--   3. every autobidding equilibrium $(m,x)$ satisfies $R_{\min}\le\mathrm{Rev}(m,x)\le R_{\max}$.
--
--   This is the revenue counterpart of the long-horizon welfare statement: the revenue benchmark of Theorem 4.5 (optimal average revenue of second-price sequences) stabilises as the horizon grows, it dominates the revenue of every single-shot autobidding equilibrium, and it exceeds the best long-horizon welfare by at most the total RoS slack $|N|\beta$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 and the revenue objective of Theorem 4.5 (pp. 18-20); revenue objective of Section 2 (p. 7)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical Filter Topology

namespace AutobidInapprox

/-- **Range of the long-horizon revenue of second-price sequences** (Definition 4.1 and the revenue
objective of Theorem 4.5, arXiv:2602.09110v1, pp. 7, 18-20). On an instance without reserve prices,
with at least one autobidder, nonnegative values and cap `M ≥ 1`, fix `β ≥ 0`. The worst and best
average revenue of length-`T` second-price sequences satisfying the `β`-approximate time-average RoS
constraints converge to limits `Rmin ≤ Rmax`; the best average welfare converges to a limit `Wmax`
with `Rmax ≤ Wmax + |N| β`; and every autobidding equilibrium has revenue in `[Rmin, Rmax]`. -/
theorem seq_revenue_limit_range {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ Rmin Rmax Wmax : ℝ,
      Tendsto (fun T : ℕ => sInf {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x})
        atTop (𝓝 Rmin) ∧
      Tendsto (fun T : ℕ => sSup {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x})
        atTop (𝓝 Rmax) ∧
      Tendsto (fun T : ℕ => sSup {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x})
        atTop (𝓝 Wmax) ∧
      Rmin ≤ Rmax ∧ Rmax ≤ Wmax + Fintype.card N * β ∧
      ∀ m x, I.IsEquilibrium m x → Rmin ≤ I.revenue m x ∧ I.revenue m x ≤ Rmax := by
  sorry

end AutobidInapprox
