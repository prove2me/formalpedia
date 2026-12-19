-- Prove2me | Theorems.hex_37.hex_d7.Thm_AutobidInapprox_seq_opt_welfare_eq_opt
-- name    : AutobidInapprox.seq_opt_welfare_eq_opt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:41:25.278485+00:00
-- url     : https://prove2.me/theorems/37d798e4-b648-5326-8f3c-72803045d748
-- title:
--   Uniform bidding attains the optimal welfare among second-price sequences
-- statement:
--   Let $I$ be an instance of parallel second-price auctions with at least one autobidder, nonnegative values $v_{ij}\ge0$ and multiplier cap $M\ge1$, and let
--
--   $$
--   \mathrm{OPT}=\max_{x\ \text{feasible}}\ \sum_{i}\sum_{j}x_{ij}v_{ij}=\sum_{j}\max_i v_{ij}
--   $$
--
--   be the optimal welfare. Fix a horizon $T\ge1$ and a slack $\beta\ge0$. For each item $j$ pick a bidder $w(j)\in\arg\max_i v_{ij}$, and consider the constant sequence in which every round uses the multipliers $m^{(t)}_i=1$ for all $i$ and allocates each item $j$ entirely to $w(j)$. Then
--
--   1. this sequence is a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1), and its average welfare equals $\mathrm{OPT}$;
--   2. consequently, the optimal average welfare over all such sequences of length $T$ is exactly $\mathrm{OPT}$:
--
--   $$
--   \sup\Bigl\{\tfrac1T\textstyle\sum_{t=1}^T\mathrm{Wel}(x^{(t)})\ :\ (m^{(t)},x^{(t)})_{t\le T}\ \text{satisfies Definition 4.1}\Bigr\}=\mathrm{OPT}.
--   $$
--
--   Under uniform bidding the highest bid on every item comes from a highest-value bidder, and the second price it pays is at most its own value, so the RoS constraints hold round by round. This formalizes the paper's remark before Theorem 1.8 that uniform multiplier $1$ is always RoS-safe, and shows that the welfare benchmark over unrestricted second-price sequences is trivial; this is why the welfare hardness of Section 4 (Theorem 4.9) is stated for responsive sequences (Definition 4.7) rather than for arbitrary sequences satisfying Definition 4.1.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), remark before Theorem 1.8 ('an autobidder always selecting a safe multiplier of 1 is guaranteed to satisfy the RoS constraint in each round'), Definition 4.1 (pp. 18-19), welfare objective of Section 2 (p. 7)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Uniform bidding attains the optimal welfare along second-price sequences** (Definition 4.1 and
the welfare objective of Section 4, arXiv:2602.09110v1, pp. 7, 18-19). On an instance with at least
one autobidder, nonnegative values and cap `M ≥ 1`, for every horizon `T ≥ 1` and slack `β ≥ 0`, the
constant sequence in which every autobidder uses multiplier `1` and every item goes to a bidder of
highest value satisfies Definition 4.1 and has average welfare equal to the optimal welfare `OPT`.
Consequently the best average welfare `OPT_T` over such sequences equals `OPT` for every `T`. -/
theorem seq_opt_welfare_eq_opt {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (T : ℕ) (hT : 1 ≤ T)
    (β : ℝ) (hβ : 0 ≤ β) :
    (∃ m x, I.IsSecondPriceSeq T β m x ∧ I.seqWelfare T x = I.optAllocWelfare) ∧
      sSup {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x} = I.optAllocWelfare := by
  sorry

end AutobidInapprox
