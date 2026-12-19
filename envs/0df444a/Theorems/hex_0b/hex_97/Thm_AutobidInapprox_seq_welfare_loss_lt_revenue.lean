-- Prove2me | Theorems.hex_0b.hex_97.Thm_AutobidInapprox_seq_welfare_loss_lt_revenue
-- name    : AutobidInapprox.seq_welfare_loss_lt_revenue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:04:38.569664+00:00
-- url     : https://prove2.me/theorems/0b97e9d8-628b-58ec-8c4f-7c318b5b3741
-- title:
--   Strict loss–revenue inequality for auction sequences
-- statement:
--   Let $I$ be an instance with at least one autobidder and nonnegative values, and let $(m^{(t)},x^{(t)})_{t=1}^T$, $T\ge1$, be a sequence of second-price auction outcomes satisfying Items 1-3 of Definition 4.1:
--
--   - multipliers lie in $[1,M]$;
--   - in each round only highest bidders win;
--   - every item is fully allocated.
--
--   If the average revenue $\frac1T\sum_t\mathrm{Rev}^{(t)}$ is positive, then
--
--   $$
--   \sup_{x^*}\mathrm{Wel}(x^*)-\frac1T\sum_{t=1}^T\mathrm{Wel}\bigl(x^{(t)}\bigr)\;<\;\frac1T\sum_{t=1}^T\mathrm{Rev}^{(t)} .
--   $$
--
--   The chain of inequalities in the proof of Proposition 2.6 (Section A.1), applied in every round, bounds the welfare loss of the sequence by its average revenue. This theorem shows that the bound is strict as soon as any payment is made.
--
--   Fix for each item a bidder of highest value, and let $B$ be the total welfare that the other winners collect over all rounds. The refined accounting gives $T\cdot\mathrm{OPT}\le\sum_t\mathrm{Wel}(x^{(t)})+\sum_t\mathrm{Rev}^{(t)}-B$. If $B=0$, each of those winners has value $0$ while being a top bidder, so all competing bids on its item are $0$ and the welfare loss is at most $0$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), proof of Proposition 2.6, Section A.1 (p. 26), applied to Items 1-3 of Definition 4.1 (pp. 18-19)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Strict loss–revenue inequality for auction sequences** (strict form of the chain of
inequalities in the proof of Proposition 2.6, arXiv:2602.09110v1, Section A.1, p. 26, applied round
by round to Items 1-3 of Definition 4.1, pp. 18-19). For any `T ≥ 1` rounds of second-price
auctions in which only highest bidders win and every item is fully allocated, on an instance with
nonnegative values and at least one autobidder, if the average revenue is positive then
`sup_{x*} Wel(x*) − (1/T) Σ_t Wel(x^{(t)}) < (1/T) Σ_t Rev^{(t)}`. -/
theorem seq_welfare_loss_lt_revenue {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (hT : 1 ≤ T)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hauc : I.IsAuctionSeq T m x)
    (hrevpos : 0 < I.seqRevenue T m x) :
    I.optAllocWelfare - I.seqWelfare T x < I.seqRevenue T m x := by
  sorry

end AutobidInapprox
