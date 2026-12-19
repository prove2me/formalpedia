-- Prove2me | Theorems.hex_2d.hex_99.Thm_AutobidInapprox_seq_single_minded
-- name    : AutobidInapprox.seq_single_minded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:06:35.833887+00:00
-- url     : https://prove2.me/theorems/2d99dad1-fdfb-591d-a5d7-de74b6da992c
-- title:
--   Sequences with single-minded autobidders lose at most $|N|\beta$ welfare
-- statement:
--   Let $I$ be an instance with at least one autobidder and nonnegative values. Assume every autobidder is single-minded: for each autobidder $i$ there is an item $j_i$ with $v_{ij}=0$ for all $j\ne j_i$. Let $\beta\ge0$, and let $\big(m^{(t)},x^{(t)}\big)_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1). Then
--
--   $$
--   \frac1T\sum_{t=1}^T\mathrm{Wel}\big(x^{(t)}\big)\;\ge\;\sup_{x^*}\mathrm{Wel}(x^*)-|N|\,\beta .
--   $$
--
--   This is the sequence analogue of the fact that every equilibrium is welfare-optimal when each autobidder values at most one item. Each autobidder can lose welfare only by overpaying on its unique valued item, and the time-average RoS constraint limits that overpayment to $\beta$ per round on average. Consequently, the welfare lower bounds of Section 4, such as Theorem 4.9, require gadgets in which some autobidder values several items.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19), sequence welfare (p. 19) and the accounting of Proposition 2.6 (p. 9, Section A.1 p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Second-price sequences are near-optimal when every autobidder values at most one item**
(Definition 4.1, arXiv:2602.09110v1, pp. 18-19, with the accounting of Proposition 2.6, p. 9). On an
instance with nonnegative values and at least one autobidder in which every autobidder `i` has
`v_{ij} = 0` for all items `j` except possibly one, every second-price sequence satisfying the
`β`-approximate time-average RoS constraints with `β ≥ 0` has average welfare at least
`sup_{x*} Wel(x*) − |N| β`. -/
theorem seq_single_minded {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j)
    (hsm : ∀ i, ∃ j0, ∀ j, j ≠ j0 → I.val i j = 0) (T : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) :
    I.optAllocWelfare ≤ I.seqWelfare T x + (Fintype.card N : ℝ) * β := by
  sorry

end AutobidInapprox
