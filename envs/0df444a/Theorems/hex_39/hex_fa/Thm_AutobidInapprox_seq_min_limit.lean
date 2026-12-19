-- Prove2me | Theorems.hex_39.hex_fa.Thm_AutobidInapprox_seq_min_limit
-- name    : AutobidInapprox.seq_min_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:02:16.836084+00:00
-- url     : https://prove2.me/theorems/39faa359-82e0-5704-b3e4-355568ca199c
-- title:
--   Minimal sequence revenue and welfare converge as $T\to\infty$ to their infima
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with a nonempty set $N$ of autobidders, nonnegative values $v_{ij}\ge0$ and multiplier cap $M\ge1$. Fix a slack $\beta\ge0$. For $T\ge1$ let
--
--   $$
--   \mathrm{MIN}^{\mathrm{Rev}}_T=\inf\{\mathrm{Rev}(m,x)\},\qquad \mathrm{MIN}^{\mathrm{Wel}}_T=\inf\{\mathrm{Wel}(x)\},
--   $$
--
--   where both infima range over second-price sequences of length $T$ satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1). $\mathrm{Rev}$ and $\mathrm{Wel}$ denote average revenue and average welfare.
--
--   Then there is a real number $L^{\mathrm{Rev}}$ with the following two properties:
--
--   1. $L^{\mathrm{Rev}}\le\mathrm{Rev}(m,x)$ for every such sequence of every length $T\ge1$.
--   2. $\mathrm{MIN}^{\mathrm{Rev}}_T\to L^{\mathrm{Rev}}$ as $T\to\infty$.
--
--   The same holds for welfare, with a limit $L^{\mathrm{Wel}}$.
--
--   In particular $L=\inf_{T\ge1}\mathrm{MIN}_T$: the worst outcome over sequences of any length is approached by long sequences. This is the worst-case (price-of-anarchy) counterpart of the asymptotics of the optimal sequence.
--
--   **Formalization Note** $\mathrm{MIN}_T$ is written as `sInf` of the set of achieved values. For $T\ge1$ this set is nonempty and has a minimum.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19), time-average RoS constraints and sequence objectives

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical Filter Topology

namespace AutobidInapprox
/-- **Worst second-price sequences: convergence of the minimum** (Definition 4.1,
arXiv:2602.09110v1, pp. 18-19). On an instance without reserve prices, with at least one autobidder,
nonnegative values and cap `M ≥ 1`, fix a slack `β ≥ 0`, and let `MIN_T` be the minimal average
revenue of second-price sequences of length `T` satisfying the `β`-approximate time-average RoS
constraints. Then `MIN_T` converges as `T → ∞` to a limit `L` that is a lower bound for the average
revenue of every such sequence of every length (so `L = inf_T MIN_T`). The same holds for average
welfare. -/
theorem seq_min_limit {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ : 0 ≤ β) :
    (∃ L : ℝ, (∀ T : ℕ, 1 ≤ T → ∀ m x, I.IsSecondPriceSeq T β m x → L ≤ I.seqRevenue T m x) ∧
      Tendsto (fun T : ℕ => sInf {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x})
        atTop (𝓝 L)) ∧
    (∃ L : ℝ, (∀ T : ℕ, 1 ≤ T → ∀ m x, I.IsSecondPriceSeq T β m x → L ≤ I.seqWelfare T x) ∧
      Tendsto (fun T : ℕ => sInf {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x})
        atTop (𝓝 L)) := by
  sorry

end AutobidInapprox
