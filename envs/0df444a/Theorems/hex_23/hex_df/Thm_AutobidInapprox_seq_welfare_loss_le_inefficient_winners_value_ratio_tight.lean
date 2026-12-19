-- Prove2me | Theorems.hex_23.hex_df.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_winners_value_ratio_tight
-- name    : AutobidInapprox.seq_welfare_loss_le_inefficient_winners_value_ratio_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:40:42.665787+00:00
-- url     : https://prove2.me/theorems/23df55ff-95df-5c8e-a3a2-fde5da929029
-- title:
--   Sequences: the inefficient-winners value ratio bound is tight
-- statement:
--   This result shows that the inefficient-winners value ratio bound for second-price sequences is tight. That bound reads
--
--   $$
--   \rho\bigl(\mathrm{OPT}-\overline{\mathrm{Wel}}_T\bigr)\le(\rho-1)\sum_{i\ \text{inefficient}}\Bigl(\frac1T\sum_{t=1}^T\sum_jx_{t,ij}v_{ij}+\beta\Bigr).
--   $$
--
--   Here an autobidder is *inefficient* if, in some round, it wins a positive fraction of an item for which its value is not the highest.
--
--   **Claim.** Let $M$ be a cap, $\rho\in[1,M]$, and $T\ge1$. There is a valid instance without reserve prices, with two autobidders and two items, and a second-price sequence of length $T$ satisfying the exact ($\beta=0$) time-average RoS constraints (Definition 4.1), in which the values on each item are within a factor $\rho$. It has $\overline{\mathrm{Wel}}_T=1$ and $\mathrm{OPT}=2-1/\rho$, and the bound holds with equality.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (p. 18) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The inefficient-winners value ratio bound for second-price sequences is tight** (Definition 4.1,
p. 18, and the argument of Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of
arXiv:2602.09110v1). For every cap `M`, every `ρ ∈ [1, M]` and every horizon `T ≥ 1` there is a
valid no-reserve instance with two autobidders and two items and a second-price sequence of length
`T` satisfying the exact (`β = 0`) time-average RoS constraints and the value ratio condition with
parameter `ρ`, with average welfare `1` and optimal welfare `2 - 1/ρ`, for which
`ρ (OPT - SeqWel) = (ρ - 1) Σ_{i inefficient} ((1/T) Σ_t Σ_j x_{t,ij} v_{ij} + β)`. -/
theorem seq_welfare_loss_le_inefficient_winners_value_ratio_tight (M ρ : ℝ) (h1 : 1 ≤ ρ) (hKM : ρ ≤ M) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧
      I.seqWelfare T x = 1 ∧ I.optAllocWelfare = 2 - 1 / ρ ∧
      ρ * (I.optAllocWelfare - I.seqWelfare T x) =
        (ρ - 1) * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
            I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + 0 else 0) := by
  sorry

end AutobidInapprox
