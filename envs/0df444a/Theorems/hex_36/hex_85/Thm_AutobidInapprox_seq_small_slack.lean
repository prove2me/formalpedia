-- Prove2me | Theorems.hex_36.hex_85.Thm_AutobidInapprox_seq_small_slack
-- name    : AutobidInapprox.seq_small_slack
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:04:17.663659+00:00
-- url     : https://prove2.me/theorems/3685ba5f-c3db-5b0a-9eaf-29af217e03b3
-- title:
--   Small RoS slack changes the optimal sequence revenue and welfare by little
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with a nonempty set $N$ of autobidders, nonnegative values $v_{ij}\ge0$ and multiplier cap $M\ge1$. Fix a number of rounds $T\ge1$ and an accuracy $\varepsilon>0$. Then there is $\delta>0$ with the following property. For every slack $\beta\le\delta$ and every second-price sequence $(m,x)$ of length $T$ satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1), there are sequences $(m^0,x^0)$ and $(\bar m^0,\bar x^0)$ of length $T$ satisfying the **exact** time-average RoS constraints ($\beta=0$) with
--
--   $$
--   \mathrm{Rev}(m,x)\le\mathrm{Rev}(m^0,x^0)+\varepsilon,\qquad \mathrm{Wel}(x)\le\mathrm{Wel}(\bar x^0)+\varepsilon.
--   $$
--
--   Thus, for a fixed number of rounds, relaxing the RoS constraints by a sufficiently small slack $\beta$ increases the optimal average revenue and the optimal average welfare by less than $\varepsilon$. Theorems 4.5 and 4.9 are stated "for a sufficiently small $\beta>0$". This lemma shows that, at a fixed horizon, the optimal objectives of the $\beta$-relaxed problems converge to those of the exact problem as $\beta\to0$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19); the 'sufficiently small β' of Theorem 4.5 (p. 20) and Theorem 4.9 (p. 22)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Small slack costs little** (Definition 4.1, arXiv:2602.09110v1, pp. 18-19; the "sufficiently
small `β`" of Theorems 4.5 and 4.9). On an instance without reserve prices, with at least one
autobidder, nonnegative values and cap `M ≥ 1`, fix a number of rounds `T ≥ 1` and `ε > 0`. Then there
is `δ > 0` such that for every slack `β ≤ δ`, every second-price sequence of length `T` satisfying the
`β`-approximate time-average RoS constraints is `ε`-dominated, in average revenue and in average
welfare, by sequences of length `T` satisfying the exact (`β = 0`) time-average RoS constraints. -/
theorem seq_small_slack {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, β ≤ δ → ∀ m x, I.IsSecondPriceSeq T β m x →
      (∃ m₀ x₀, I.IsSecondPriceSeq T 0 m₀ x₀ ∧ I.seqRevenue T m x ≤ I.seqRevenue T m₀ x₀ + ε) ∧
      (∃ m₀ x₀, I.IsSecondPriceSeq T 0 m₀ x₀ ∧ I.seqWelfare T x ≤ I.seqWelfare T x₀ + ε) := by
  sorry

end AutobidInapprox
