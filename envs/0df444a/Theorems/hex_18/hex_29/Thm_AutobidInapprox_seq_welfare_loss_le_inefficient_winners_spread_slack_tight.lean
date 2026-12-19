-- Prove2me | Theorems.hex_18.hex_29.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_winners_spread_slack_tight
-- name    : AutobidInapprox.seq_welfare_loss_le_inefficient_winners_spread_slack_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:23:47.541661+00:00
-- url     : https://prove2.me/theorems/18297466-1139-55f4-94e1-6a08df2b0910
-- title:
--   The sequence inefficient-winners spread / value-ratio bounds are tight with their slack term $\beta$
-- statement:
--   This result shows that the spread and value-ratio inefficient-winners bounds for second-price sequences are attained with equality, including their RoS slack term $\beta$.
--
--   For a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints, call an autobidder $i$ *inefficient* if in some round it wins a positive fraction of an item it does not value most. Write
--
--   $$
--   W_i=\frac1T\sum_{t=1}^T\sum_jx^{(t)}_{ij}v_{ij}
--   $$
--
--   for $i$'s average welfare. Both bounds have the form
--
--   $$
--   \kappa\bigl(\mathrm{OPT}-\mathrm{SeqWel}\bigr)\le(\kappa-1)\sum_{i\ \text{inefficient}}\bigl(W_i+\beta\bigr).
--   $$
--
--   In the spread bound, $\kappa$ bounds the ratio of multipliers in each round ($m^{(t)}_i\le\kappa m^{(t)}_{i'}$). In the value-ratio bound, $\kappa$ bounds the ratio of positive values on each item ($v_{i'j}\le\kappa v_{ij}$ whenever $v_{ij}>0$).
--
--   **Claim.** Let $1\le\kappa\le M$, $\beta\in[0,1-1/\kappa]$ and $T\ge1$. There is a valid instance without reserve prices, with two autobidders and two items, whose values satisfy the ratio-$\kappa$ condition. Together with it there is a second-price sequence of length $T$, satisfying the $\beta$-approximate time-average RoS constraints, whose multipliers satisfy the spread-$\kappa$ condition, such that
--
--   1. $\mathrm{SeqWel}=1-\beta$;
--   2. $\mathrm{OPT}=2-\beta-1/\kappa$;
--   3. both bounds hold with equality.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The sequence inefficient-winners spread and value-ratio bounds are tight with their slack
term** (Definition 4.1, pp. 18-19, and the argument of Proposition 2.6, p. 9, with its proof in
Section A.1, p. 26, of arXiv:2602.09110v1). For every cap `M`, every `κ ∈ [1, M]`, every slack
`β ∈ [0, 1 - 1/κ]` and every horizon `T ≥ 1` there is a valid no-reserve instance with two
autobidders and two items whose positive values on each item are within a factor `κ` of each other,
and a second-price sequence of length `T` satisfying the `β`-approximate time-average RoS
constraints whose multipliers are within a factor `κ` of each other in every round, of average
welfare `1 - β` and optimal welfare `2 - β - 1/κ`, for which
`κ (OPT - SeqWel) = (κ - 1) Σ_{i inefficient} ((1/T) Σ_t Σ_j x_{t,ij} v_{ij} + β)`. -/
theorem seq_welfare_loss_le_inefficient_winners_spread_slack_tight (M κ β : ℝ) (hκ : 1 ≤ κ) (hκM : κ ≤ M) (hβ0 : 0 ≤ β) (hβM : β ≤ 1 - 1 / κ)
    (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T β m x ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ κ * m t i') ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ κ * I.val i j) ∧
      I.seqWelfare T x = 1 - β ∧ I.optAllocWelfare = 2 - β - 1 / κ ∧
      κ * (I.optAllocWelfare - I.seqWelfare T x) =
        (κ - 1) * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
            I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + β else 0) := by
  sorry

end AutobidInapprox
