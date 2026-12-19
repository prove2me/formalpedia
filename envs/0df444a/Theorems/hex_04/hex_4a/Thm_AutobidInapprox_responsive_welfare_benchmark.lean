-- Prove2me | Theorems.hex_04.hex_4a.Thm_AutobidInapprox_responsive_welfare_benchmark
-- name    : AutobidInapprox.responsive_welfare_benchmark
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:47:43.995976+00:00
-- url     : https://prove2.me/theorems/044aedc1-1136-539a-961c-db74b5c67646
-- title:
--   The responsive-sequence welfare benchmark of Theorem 4.9 is well defined and within a factor 2 of OPT
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with at least one autobidder, nonnegative values and multiplier cap $M\ge1$. Fix a horizon $T\ge1$ and parameters $\alpha,\beta\ge0$, $0<\mu<1$, and let
--
--   $$
--   \mathcal W=\Bigl\{\tfrac1T\textstyle\sum_{t=1}^T\mathrm{Wel}(x^{(t)})\ :\ (m^{(t)},x^{(t)})_{t=1}^T \text{ is an }(\alpha,\beta,\mu)\text{-approximate responsive learning sequence}\Bigr\}
--   $$
--
--   be the set of average welfares of responsive learning sequences (Definition 4.7), and $W^\ast=\sup\mathcal W$ the welfare benchmark of Theorem 4.9. Then
--
--   1. $\mathcal W$ is nonempty and bounded above;
--   2. $W^\ast\le\mathrm{OPT}$, the optimal welfare of a feasible allocation;
--   3. every $w\in\mathcal W$ satisfies $\mathrm{OPT}\le 2w+|N|\beta$, and in particular $\mathrm{OPT}\le 2W^\ast+|N|\beta$.
--
--   Thus the optimization problem of Theorem 4.9 is well posed: its feasible set is nonempty (responsive learning sequences always exist), and every feasible point is a $2$-approximation of $\mathrm{OPT}$, hence of $W^\ast$, up to the additive slack $|N|\beta$. The hardness threshold $2e/(2e-1)$ of Theorem 4.9 lies strictly between $1$ and this trivial factor $2$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.7 and Theorem 4.9 (pp. 21-22), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The welfare benchmark of Theorem 4.9 is well defined and within a factor 2 of `OPT`**
(Definition 4.7, Theorem 4.9 and Proposition 2.6, arXiv:2602.09110v1, pp. 7, 21-22). On an instance
without reserve prices, with at least one autobidder, nonnegative values and cap `M ≥ 1`, let
`T ≥ 1`, `α, β ≥ 0` and `0 < μ < 1`, and let `W*` be the supremum of the average welfare over all
`(α, β, μ)`-approximate responsive learning sequences of length `T`. The set of these welfares is
nonempty and bounded above, `W* ≤ OPT`, and every such sequence (hence also `W*`) has average welfare
`W` with `OPT ≤ 2 W + |N| β`. -/
theorem responsive_welfare_benchmark {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (α β μ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    let W := {w | ∃ m x, I.IsResponsive T α β μ m x ∧ w = I.seqWelfare T x}
    W.Nonempty ∧ BddAbove W ∧ sSup W ≤ I.optAllocWelfare ∧
      I.optAllocWelfare ≤ 2 * sSup W + Fintype.card N * β ∧
      ∀ w ∈ W, I.optAllocWelfare ≤ 2 * w + Fintype.card N * β := by
  sorry

end AutobidInapprox
