-- Prove2me | Theorems.hex_13.hex_4d.Thm_AutobidInapprox_seq_opt_limit
-- name    : AutobidInapprox.seq_opt_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:00:26.532193+00:00
-- url     : https://prove2.me/theorems/134d5f1e-1c4f-584f-8d89-5be06df25ed0
-- title:
--   Optimal sequence revenue and welfare converge as $T\to\infty$ to their suprema
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with a nonempty set $N$ of autobidders, nonnegative values $v_{ij}\ge0$ and multiplier cap $M\ge1$. Fix a slack $\beta\ge0$. For $T\ge1$ let
--
--   $$
--   \mathrm{OPT}^{\mathrm{Rev}}_T=\sup\{\mathrm{Rev}(m,x)\},\qquad \mathrm{OPT}^{\mathrm{Wel}}_T=\sup\{\mathrm{Wel}(x)\},
--   $$
--
--   where both suprema range over second-price sequences $(m^{(t)},x^{(t)})_{t=1}^{T}$ of length $T$ satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1). $\mathrm{Rev}$ and $\mathrm{Wel}$ denote average revenue and average welfare.
--
--   Then there is a real number $L^{\mathrm{Rev}}$ with the following two properties:
--
--   1. $\mathrm{Rev}(m,x)\le L^{\mathrm{Rev}}$ for every such sequence of every length $T\ge1$.
--   2. $\mathrm{OPT}^{\mathrm{Rev}}_T\to L^{\mathrm{Rev}}$ as $T\to\infty$.
--
--   The same holds for welfare, with a limit $L^{\mathrm{Wel}}$.
--
--   In particular $L^{\mathrm{Rev}}=\sup_{T\ge1}\mathrm{OPT}^{\mathrm{Rev}}_T$ and $L^{\mathrm{Wel}}=\sup_{T\ge1}\mathrm{OPT}^{\mathrm{Wel}}_T$. The best value achievable with sequences of any length is approached by sufficiently long sequences. This makes the benchmark in Theorem 4.5, a gap statement quantified over all numbers of rounds $T$, well behaved in $T$.
--
--   **Formalization Note** $\mathrm{OPT}_T$ is written as `sSup` of the set of achieved values. For $T\ge1$ this set is nonempty and has a maximum.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and the optimal-revenue benchmark of Theorem 4.5 (pp. 19-20)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical Filter Topology

namespace AutobidInapprox
/-- **Long second-price sequences are asymptotically optimal** (Definition 4.1 and the benchmark of
Theorem 4.5, arXiv:2602.09110v1, pp. 18-20). On an instance without reserve prices, with at least one
autobidder, nonnegative values and cap `M ≥ 1`, fix a slack `β ≥ 0`, and let `OPT_T` be the optimal
average revenue of second-price sequences of length `T` satisfying the `β`-approximate time-average
RoS constraints. Then `OPT_T` converges as `T → ∞` to a limit `L` that bounds the average revenue of
every such sequence of every length (so `L = sup_T OPT_T`). The same holds for average welfare. -/
theorem seq_opt_limit {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ : 0 ≤ β) :
    (∃ L : ℝ, (∀ T : ℕ, 1 ≤ T → ∀ m x, I.IsSecondPriceSeq T β m x → I.seqRevenue T m x ≤ L) ∧
      Tendsto (fun T : ℕ => sSup {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x})
        atTop (𝓝 L)) ∧
    (∃ L : ℝ, (∀ T : ℕ, 1 ≤ T → ∀ m x, I.IsSecondPriceSeq T β m x → I.seqWelfare T x ≤ L) ∧
      Tendsto (fun T : ℕ => sSup {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x})
        atTop (𝓝 L)) := by
  sorry

end AutobidInapprox
