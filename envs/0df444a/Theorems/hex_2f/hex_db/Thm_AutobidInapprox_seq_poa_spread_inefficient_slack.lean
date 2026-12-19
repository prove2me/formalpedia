-- Prove2me | Theorems.hex_2f.hex_db.Thm_AutobidInapprox_seq_poa_spread_inefficient_slack
-- name    : AutobidInapprox.seq_poa_spread_inefficient_slack
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:18:49.134105+00:00
-- url     : https://prove2.me/theorems/2fdb8e70-dedf-559b-a83c-a313cf45b068
-- title:
--   Sequence PoA under multiplier spread $\kappa$ with slack charged to inefficient winners
-- statement:
--   This is the multiplier-spread form of the price-of-anarchy bound for second-price sequences (Definition 4.1), with the slack charged only to autobidders that cause inefficiency.
--
--   Let $I$ be an autobidding instance with nonnegative values $v_{ij}\ge0$, and let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average return-on-spend constraints. Suppose there is a constant $\kappa\ge1$ such that, in every round $t$, $m^{(t)}_i\le\kappa\, m^{(t)}_{i'}$ for all bidders $i,i'$. Let $k$ be the number of *inefficient winners*: bidders $i$ that in some round $t\le T$ receive a positive fraction $x^{(t)}_{ij}>0$ of an item $j$ with $v_{ij}<\max_{i'}v_{i'j}$. Then
--   $$\kappa\cdot\mathrm{OPT}\le(2\kappa-1)\,\mathrm{SeqWel}+(\kappa-1)\,\beta\,k.$$
--
--   This sharpens the slack term $(\kappa-1)\,|N|\,\beta$ of the standard spread bound, because $k\le|N|$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Multiplier-spread price of anarchy of second-price sequences with slack charged only to
inefficient winners** (Definition 4.1, pp. 18-19, of arXiv:2602.09110v1, with the argument of
Proposition 2.6, p. 9). If in every round all multipliers are within a factor `κ ≥ 1` of each
other, then `κ · OPT ≤ (2κ - 1) SeqWel + (κ - 1) β k`, where `k` is the number of autobidders that
in some round win part of an item they do not value most. This sharpens the slack term
`(κ - 1) |N| β` of `seq_poa_multiplier_spread`. -/
theorem seq_poa_spread_inefficient_slack {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (κ : ℝ)
    (hκ1 : 1 ≤ κ) (hκ : ∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ κ * m t i') :
    κ * I.optAllocWelfare ≤
      (2 * κ - 1) * I.seqWelfare T x +
        (κ - 1) * β * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) then 1 else 0) := by
  sorry

end AutobidInapprox
