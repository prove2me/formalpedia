-- Prove2me | Theorems.hex_30.hex_4b.Thm_AutobidInapprox_seq_poa_cap_inefficient_slack
-- name    : AutobidInapprox.seq_poa_cap_inefficient_slack
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:14:05.86985+00:00
-- url     : https://prove2.me/theorems/304b08ac-8a86-528d-a047-fd91891f7aa7
-- title:
--   Sequence PoA with slack charged to inefficient winners: $M\cdot OPT\le(2M-1)SeqWel+(M-1)\beta k$
-- statement:
--   This is a sharpening of the price-of-anarchy bound for second-price sequences (Definition 4.1), in which the slack is charged only to autobidders that actually cause inefficiency.
--
--   Let $I$ be an autobidding instance with bidders $N$, items $S$, nonnegative values $v_{ij}\ge 0$ and multiplier cap $M\ge 1$. Let $(m^{(t)},x^{(t)})_{t=1}^{T}$ be a second-price sequence: every round $t$ is a valid second-price auction outcome with multipliers $m^{(t)}_i\in[1,M]$ and fully allocated items, and each autobidder satisfies the $\beta$-approximate time-average return-on-spend constraint. Write
--   $$\mathrm{SeqWel}=\frac1T\sum_{t=1}^{T}\sum_{i\in N}\sum_{j\in S}x^{(t)}_{ij}v_{ij}$$
--   for the average welfare and $\mathrm{OPT}=\sum_{j}\max_i v_{ij}$ for the optimal welfare. Call bidder $i$ an *inefficient winner* if in some round $t\in\{1,\dots,T\}$ it receives a positive fraction $x^{(t)}_{ij}>0$ of an item $j$ with $v_{ij}<\max_{i'}v_{i'j}$, and let $k$ be the number of inefficient winners. Then
--   $$M\cdot\mathrm{OPT}\;\le\;(2M-1)\,\mathrm{SeqWel}\;+\;(M-1)\,\beta\,k .$$
--
--   Compared with the slack term $(M-1)\,|N|\,\beta$ in the standard sequence bound, only the $k\le |N|$ inefficient winners are charged; in particular, a sequence with no inefficient winner is optimal.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Price of anarchy of second-price sequences with slack charged only to inefficient winners**
(Definition 4.1, pp. 18-19, of arXiv:2602.09110v1, with the argument of Proposition 2.6, p. 9,
and its proof in Section A.1, p. 26). Let `(m^{(t)}, x^{(t)})_{t=1}^T` be a second-price sequence
satisfying the `β`-approximate time-average RoS constraints on an instance with nonnegative values
and cap `M`, and let `k` be the number of *inefficient winners* (autobidders that in some round win
part of an item they do not value most). Then `M · OPT ≤ (2M - 1) SeqWel + (M - 1) β k`. This
sharpens the slack term `(M - 1) |N| β`, in which every autobidder is charged. -/
theorem seq_poa_cap_inefficient_slack {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) :
    I.M * I.optAllocWelfare ≤
      (2 * I.M - 1) * I.seqWelfare T x +
        (I.M - 1) * β * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) then 1 else 0) := by
  sorry

end AutobidInapprox
