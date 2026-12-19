-- Prove2me | Theorems.hex_14.hex_40.Thm_AutobidInapprox_seq_poa_spread_min_slack
-- name    : AutobidInapprox.seq_poa_spread_min_slack
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:35:07.418086+00:00
-- url     : https://prove2.me/theorems/144003b6-154f-5ddb-bce7-c0a60c2447df
-- title:
--   Sequence PoA under spread $\kappa$ with per-bidder capped slack
-- statement:
--   This is the multiplier-spread form of the price-of-anarchy bound for second-price sequences (Definition 4.1), with each autobidder's slack capped by its own welfare.
--
--   Let $I$ be an autobidding instance with nonnegative values $v_{ij}\ge0$ and multiplier cap $M$. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average return-on-spend constraints. Suppose there is $\kappa\ge1$ with $m^{(t)}_i\le\kappa\,m^{(t)}_{i'}$ for all rounds $t$ and bidders $i,i'$. Let $W_i=\frac1T\sum_t\sum_jx^{(t)}_{ij}v_{ij}$ be the time-average welfare of autobidder $i$. Then
--   $$\kappa\cdot\mathrm{OPT}\le(2\kappa-1)\,\mathrm{SeqWel}+(\kappa-1)\sum_{i}\min\bigl(\beta,(M-1)W_i\bigr).$$
--
--   Since each minimum is at most $\beta$, this implies the spread bound with slack term $(\kappa-1)|N|\beta$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Multiplier-spread price of anarchy of second-price sequences with per-bidder capped slack**
(Definition 4.1, pp. 18-19, of arXiv:2602.09110v1, with the argument of Proposition 2.6, p. 9).
If in every round all multipliers are within a factor `κ ≥ 1` of each other, then
`κ · OPT ≤ (2κ - 1) SeqWel + (κ - 1) Σ_i min(β, (M - 1) W_i)`, where `W_i` is the time-average
welfare of autobidder `i`. -/
theorem seq_poa_spread_min_slack {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (κ : ℝ)
    (hκ1 : 1 ≤ κ) (hκ : ∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ κ * m t i') :
    κ * I.optAllocWelfare ≤
      (2 * κ - 1) * I.seqWelfare T x + (κ - 1) *
        ∑ i, min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j)) := by
  sorry

end AutobidInapprox
