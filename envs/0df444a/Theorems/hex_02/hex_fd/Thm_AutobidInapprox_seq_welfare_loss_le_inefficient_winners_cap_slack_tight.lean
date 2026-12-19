-- Prove2me | Theorems.hex_02.hex_fd.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_winners_cap_slack_tight
-- name    : AutobidInapprox.seq_welfare_loss_le_inefficient_winners_cap_slack_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:20:51.17148+00:00
-- url     : https://prove2.me/theorems/02fdbf91-c75e-5981-96b0-27c1af074df2
-- title:
--   The sequence inefficient-winners cap bound is tight with its RoS slack term $\beta$
-- statement:
--   This result shows that the slack term $\beta$ in the inefficient-winners cap bound for second-price sequences cannot be dropped, and that the bound is attained with equality for every admissible slack.
--
--   For a second-price sequence $(m^{(t)},x^{(t)})_{t=1}^T$ satisfying the $\beta$-approximate time-average RoS constraints, call an autobidder $i$ *inefficient* if in some round it wins a positive fraction of an item it does not value most. The bound reads
--
--   $$
--   M\bigl(\mathrm{OPT}-\mathrm{SeqWel}\bigr)\le(M-1)\sum_{i\ \text{inefficient}}\Bigl(\frac1T\sum_{t=1}^T\sum_jx^{(t)}_{ij}v_{ij}+\beta\Bigr).
--   $$
--
--   **Claim.** Let $M\ge1$, let $\beta\in[0,1-1/M]$, and let $T\ge1$. There is a valid instance without reserve prices, with two autobidders and two items, together with a second-price sequence of length $T$ satisfying the $\beta$-approximate time-average RoS constraints, such that
--
--   1. $\mathrm{SeqWel}=1-\beta$;
--   2. $\mathrm{OPT}=2-\beta-\frac1M$;
--   3. the bound holds with equality.
--
--   In this example the inefficient winner's average welfare is only $1-\beta$. Without the $+\beta$ term the right-hand side would be $(M-1)(1-\beta)$, strictly smaller than the welfare loss $M-1$ whenever $M>1$ and $\beta>0$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The slack term `β` in the inefficient-winners cap bound for second-price sequences is
needed** (Definition 4.1, pp. 18-19, and the argument of Proposition 2.6, p. 9, with its proof in
Section A.1, p. 26, of arXiv:2602.09110v1). For every cap `M ≥ 1`, every slack
`β ∈ [0, 1 - 1/M]` and every horizon `T ≥ 1` there is a valid no-reserve instance with two
autobidders and two items and a second-price sequence of length `T` satisfying the
`β`-approximate time-average RoS constraints, of average welfare `1 - β` and optimal welfare
`2 - β - 1/M`, for which the bound
`M (OPT - SeqWel) ≤ (M - 1) Σ_{i inefficient} ((1/T) Σ_t Σ_j x_{t,ij} v_{ij} + β)` holds with
equality. -/
theorem seq_welfare_loss_le_inefficient_winners_cap_slack_tight (M β : ℝ) (hM : 1 ≤ M) (hβ0 : 0 ≤ β) (hβM : β ≤ 1 - 1 / M) (T : ℕ)
    (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T β m x ∧
      I.seqWelfare T x = 1 - β ∧ I.optAllocWelfare = 2 - β - 1 / M ∧
      I.M * (I.optAllocWelfare - I.seqWelfare T x) =
        (I.M - 1) * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
            I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + β else 0) := by
  sorry

end AutobidInapprox
