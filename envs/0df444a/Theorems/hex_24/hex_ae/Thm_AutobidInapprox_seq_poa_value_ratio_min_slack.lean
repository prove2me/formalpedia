-- Prove2me | Theorems.hex_24.hex_ae.Thm_AutobidInapprox_seq_poa_value_ratio_min_slack
-- name    : AutobidInapprox.seq_poa_value_ratio_min_slack
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:35:23.428811+00:00
-- url     : https://prove2.me/theorems/24aef112-6322-5ca3-bc59-88a9484a87b6
-- title:
--   Sequence PoA under value ratio $\rho$ with per-bidder capped slack
-- statement:
--   This is the value-ratio form of the price-of-anarchy bound for second-price sequences (Definition 4.1), with each autobidder's slack capped by its own welfare.
--
--   Let $I$ be an autobidding instance with nonnegative values $v_{ij}\ge0$ and multiplier cap $M$. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average return-on-spend constraints. Suppose there is $\rho\ge1$ with $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$. Let $W_i=\frac1T\sum_t\sum_jx^{(t)}_{ij}v_{ij}$ be the time-average welfare of autobidder $i$. Then
--   $$\rho\cdot\mathrm{OPT}\le(2\rho-1)\,\mathrm{SeqWel}+(\rho-1)\sum_{i}\min\bigl(\beta,(M-1)W_i\bigr).$$
--
--   Since each minimum is at most $\beta$, this implies the value-ratio bound with slack term $(\rho-1)|N|\beta$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Value-ratio price of anarchy of second-price sequences with per-bidder capped slack**
(Definition 4.1, pp. 18-19, of arXiv:2602.09110v1, with the argument of Proposition 2.6, p. 9).
If on every item all positive values are within a factor `ρ ≥ 1` of every other value, then
`ρ · OPT ≤ (2ρ - 1) SeqWel + (ρ - 1) Σ_i min(β, (M - 1) W_i)`, where `W_i` is the time-average
welfare of autobidder `i`. -/
theorem seq_poa_value_ratio_min_slack {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (ρ : ℝ)
    (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * I.optAllocWelfare ≤
      (2 * ρ - 1) * I.seqWelfare T x + (ρ - 1) *
        ∑ i, min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j)) := by
  sorry

end AutobidInapprox
