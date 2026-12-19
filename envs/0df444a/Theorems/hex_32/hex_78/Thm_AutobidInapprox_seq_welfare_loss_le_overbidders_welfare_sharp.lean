-- Prove2me | Theorems.hex_32.hex_78.Thm_AutobidInapprox_seq_welfare_loss_le_overbidders_welfare_sharp
-- name    : AutobidInapprox.seq_welfare_loss_le_overbidders_welfare_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:33:54.784714+00:00
-- url     : https://prove2.me/theorems/32781b97-d426-5fb3-b444-b1baf1567ee1
-- title:
--   Sequences: the overbidders welfare-loss bound is sharp as $M\to\infty$
-- statement:
--   This result shows that the overbidders bound for second-price sequences is sharp in the limit of a large multiplier cap. That bound reads
--
--   $$
--   \mathrm{OPT}-\overline{\mathrm{Wel}}_T\le\sum_{i\ \text{overbidder}}\Bigl(\frac1T\sum_{t=1}^T\sum_jx_{t,ij}v_{ij}+\beta\Bigr).
--   $$
--
--   Here an *overbidder* is an autobidder whose multiplier exceeds $1$ in some round.
--
--   **Claim.** For every cap $M>1$ and every horizon $T\ge1$ there is a valid instance without reserve prices, with two autobidders and two items, and a second-price sequence of length $T$ satisfying the exact ($\beta=0$) time-average RoS constraints (Definition 4.1), such that
--
--   $$
--   \sum_{i\ \text{overbidder}}\frac1T\sum_{t=1}^T\sum_jx_{t,ij}v_{ij}=1,\qquad\mathrm{OPT}-\overline{\mathrm{Wel}}_T=1-\frac1M.
--   $$
--
--   The ratio of the welfare loss to the bound is $1-1/M$, which tends to $1$ as $M\to\infty$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (p. 18) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The overbidders bound for second-price sequences is asymptotically sharp** (Definition 4.1,
p. 18, and the argument of Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of
arXiv:2602.09110v1). For every cap `M > 1` and horizon `T ≥ 1` there is a valid no-reserve
instance with two autobidders and two items and a second-price sequence of length `T` satisfying
the exact (`β = 0`) time-average RoS constraints, in which the overbidders (autobidders with
multiplier above `1` in some round) collect average welfare `1` plus `β = 0` while the welfare loss
`OPT - SeqWel` is `1 - 1/M`. As `M → ∞` the bound
`OPT - SeqWel ≤ Σ_{overbidders} ((1/T) Σ_t Σ_j x_{t,ij} v_{ij} + β)` is therefore attained in the
limit. -/
theorem seq_welfare_loss_le_overbidders_welfare_sharp (M : ℝ) (hM1 : 1 < M) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      ∑ i, (if ∃ t ∈ Finset.Icc 1 T, 1 < m t i
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + 0 else 0) = 1 ∧
      I.optAllocWelfare - I.seqWelfare T x = 1 - 1 / M := by
  sorry

end AutobidInapprox
