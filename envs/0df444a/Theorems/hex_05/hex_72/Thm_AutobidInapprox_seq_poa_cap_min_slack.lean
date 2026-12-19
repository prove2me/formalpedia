-- Prove2me | Theorems.hex_05.hex_72.Thm_AutobidInapprox_seq_poa_cap_min_slack
-- name    : AutobidInapprox.seq_poa_cap_min_slack
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:30:20.990679+00:00
-- url     : https://prove2.me/theorems/05721dab-07dc-5aae-a45a-261e1c75a1ed
-- title:
--   Sequence PoA: $M\cdot OPT\le(2M-1)SeqWel+(M-1)\sum_i\min(\beta,(M-1)W_i)$
-- statement:
--   This is a refinement of the price-of-anarchy bound for second-price sequences (Definition 4.1) in which each autobidder's slack is capped by its own welfare.
--
--   Let $I$ be an autobidding instance with nonnegative values $v_{ij}\ge0$ and multiplier cap $M$. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average return-on-spend constraints. For each autobidder $i$, let
--   $$W_i=\frac1T\sum_{t=1}^T\sum_jx^{(t)}_{ij}v_{ij}$$
--   be its time-average welfare, and let $\mathrm{OPT}=\sum_j\max_iv_{ij}$. Then
--   $$M\cdot\mathrm{OPT}\;\le\;(2M-1)\,\mathrm{SeqWel}+(M-1)\sum_{i\in N}\min\bigl(\beta,(M-1)W_i\bigr).$$
--
--   Since each minimum is at most $\beta$, this implies the bound $M\cdot\mathrm{OPT}\le(2M-1)\mathrm{SeqWel}+(M-1)|N|\beta$. In addition, autobidders with small time-average welfare contribute little slack, and those that never win contribute none.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Price of anarchy of second-price sequences with per-bidder capped slack** (Definition 4.1,
pp. 18-19, of arXiv:2602.09110v1, with the argument of Proposition 2.6, p. 9). For a second-price
sequence satisfying the `β`-approximate time-average RoS constraints on an instance with
nonnegative values and cap `M`,
`M · OPT ≤ (2M - 1) SeqWel + (M - 1) Σ_i min(β, (M - 1) W_i)`, where `W_i` is the time-average
welfare of autobidder `i`. This refines the slack term `(M - 1) |N| β` of
`seq_poa_two_minus_inv_cap`. -/
theorem seq_poa_cap_min_slack {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) :
    I.M * I.optAllocWelfare ≤
      (2 * I.M - 1) * I.seqWelfare T x + (I.M - 1) *
        ∑ i, min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j)) := by
  sorry

end AutobidInapprox
