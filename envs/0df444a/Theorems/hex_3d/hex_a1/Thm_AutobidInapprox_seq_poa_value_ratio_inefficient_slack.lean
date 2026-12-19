-- Prove2me | Theorems.hex_3d.hex_a1.Thm_AutobidInapprox_seq_poa_value_ratio_inefficient_slack
-- name    : AutobidInapprox.seq_poa_value_ratio_inefficient_slack
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:19:05.241381+00:00
-- url     : https://prove2.me/theorems/3da1a20b-f9af-5184-ad38-df3500930d35
-- title:
--   Sequence PoA under value ratio $\rho$ with slack charged to inefficient winners
-- statement:
--   This is the value-ratio form of the price-of-anarchy bound for second-price sequences (Definition 4.1), with the slack charged only to autobidders that cause inefficiency.
--
--   Let $I$ be an autobidding instance with nonnegative values $v_{ij}\ge0$, and let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average return-on-spend constraints. Suppose there is a constant $\rho\ge1$ such that, for every item $j$ and all bidders $i,i'$ with $v_{ij}>0$, we have $v_{i'j}\le\rho\,v_{ij}$. Let $k$ be the number of *inefficient winners*: bidders that in some round win a positive fraction of an item they do not value most. Then
--   $$\rho\cdot\mathrm{OPT}\le(2\rho-1)\,\mathrm{SeqWel}+(\rho-1)\,\beta\,k.$$
--
--   This sharpens the slack term $(\rho-1)\,|N|\,\beta$ of the standard value-ratio bound, because $k\le|N|$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Value-ratio price of anarchy of second-price sequences with slack charged only to
inefficient winners** (Definition 4.1, pp. 18-19, of arXiv:2602.09110v1, with the argument of
Proposition 2.6, p. 9). If on every item all positive values are within a factor `ρ ≥ 1` of
every other value, then `ρ · OPT ≤ (2ρ - 1) SeqWel + (ρ - 1) β k`, where `k` is the number of
autobidders that in some round win part of an item they do not value most. This sharpens the
slack term `(ρ - 1) |N| β` of `seq_poa_value_ratio`. -/
theorem seq_poa_value_ratio_inefficient_slack {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (ρ : ℝ)
    (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * I.optAllocWelfare ≤
      (2 * ρ - 1) * I.seqWelfare T x +
        (ρ - 1) * β * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) then 1 else 0) := by
  sorry

end AutobidInapprox
