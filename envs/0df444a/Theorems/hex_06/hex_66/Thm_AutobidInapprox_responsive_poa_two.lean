-- Prove2me | Theorems.hex_06.hex_66.Thm_AutobidInapprox_responsive_poa_two
-- name    : AutobidInapprox.responsive_poa_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:46:29.223204+00:00
-- url     : https://prove2.me/theorems/06664283-31d2-57e4-92d9-0cbe135d047d
-- title:
--   Responsive learning sequences approximate the optimal welfare within a factor 2 (up to slack)
-- statement:
--   Let $I$ be an instance of parallel second-price auctions with at least one autobidder and nonnegative values, and let $(m^{(t)},x^{(t)})_{t=1}^{T}$ be an $(\alpha,\beta,\mu)$-approximate responsive learning sequence (Definition 4.7). Writing $W=\frac1T\sum_{t=1}^T\mathrm{Wel}(x^{(t)})$ for its average welfare and $\mathrm{OPT}$ for the optimal welfare of a feasible allocation,
--
--   $$
--   W\ \le\ \mathrm{OPT}\ \le\ 2W+|N|\beta .
--   $$
--
--   So every responsive learning sequence approximates the optimal welfare within a factor $2$, up to the additive RoS slack $|N|\beta$. This is the trivial approximation guarantee (the price-of-anarchy bound of Proposition 2.6, extended to sequences) against which the hardness threshold $2e/(2e-1)$ of Theorem 4.9 (Theorem 1.8) is measured.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Proposition 2.6 (p. 7), Definition 4.7 and Theorem 4.9 (p. 21), Theorem 1.8 (p. 6)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Every responsive learning sequence is a 2-approximation up to the slack** (Proposition 2.6
applied to Definition 4.7, arXiv:2602.09110v1, pp. 7, 21; the trivial factor against which
Theorem 4.9's `2e/(2e − 1)` threshold is measured). On an instance with at least one autobidder and
nonnegative values, every `(α, β, μ)`-approximate responsive learning sequence of length `T` has
average welfare `W` with `W ≤ OPT ≤ 2 W + |N| β`. -/
theorem responsive_poa_two {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (α β μ : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsResponsive T α β μ m x) :
    I.optAllocWelfare ≤ 2 * I.seqWelfare T x + Fintype.card N * β ∧
      I.seqWelfare T x ≤ I.optAllocWelfare := by
  sorry

end AutobidInapprox
