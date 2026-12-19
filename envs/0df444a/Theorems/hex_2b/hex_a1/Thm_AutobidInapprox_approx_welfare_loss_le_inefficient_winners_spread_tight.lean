-- Prove2me | Theorems.hex_2b.hex_a1.Thm_AutobidInapprox_approx_welfare_loss_le_inefficient_winners_spread_tight
-- name    : AutobidInapprox.approx_welfare_loss_le_inefficient_winners_spread_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:56:04.457694+00:00
-- url     : https://prove2.me/theorems/2ba16743-e062-5a73-80ba-c62769552880
-- title:
--   The approximate inefficient-winners spread bound $(1-\beta)\kappa(\mathrm{OPT}-\mathrm{Wel})\le(\kappa-1+\beta)\mathrm{Wel}_{\mathrm{ineff}}$ is tight
-- statement:
--   This result shows that the multiplier-spread inefficient-winners bound for approximate autobidding equilibria is attained with equality.
--
--   The bound concerns a $\beta$-approximate equilibrium whose multipliers are within a factor $\kappa\ge1$ of each other ($m_i\le\kappa m_{i'}$). Call an autobidder $i$ *inefficient* if it wins a positive fraction of an item it does not value most. The bound reads
--
--   $$
--   (1-\beta)\,\kappa\,(\mathrm{OPT}-\mathrm{Wel})\le\bigl(\kappa-(1-\beta)\bigr)\sum_{i\ \text{inefficient}}\sum_j x_{ij}v_{ij}.
--   $$
--
--   **Claim.** For every cap $M$, every spread $\kappa\in[1,M]$ and every $\beta\in[0,1)$ there is a valid instance without reserve prices, with two autobidders and two items, together with a $\beta$-approximate autobidding equilibrium $x$ whose multipliers satisfy $m_i\le\kappa m_{i'}$, such that
--
--   1. $\mathrm{Wel}(x)=(1-\beta)\kappa$;
--   2. $\mathrm{OPT}=(2-\beta)\kappa-(1-\beta)$;
--   3. the inequality above holds with equality.
--
--   So the constant $\kappa-(1-\beta)$ cannot be lowered for any $(\kappa,\beta)$, whatever the cap.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The approximate inefficient-winners multiplier-spread bound is tight** (Definition 2.5, p. 9,
and the argument of Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of
arXiv:2602.09110v1). For every cap `M`, every `κ ∈ [1, M]` and every `β ∈ [0, 1)` there is a valid
no-reserve instance with two autobidders and two items and a `β`-approximate autobidding equilibrium
`x` whose multipliers satisfy `m_i ≤ κ m_{i'}`, of welfare `(1 - β) κ`, with optimal welfare
`(2 - β) κ - (1 - β)`, for which
`(1 - β) κ (OPT - Wel(x)) = (κ - (1 - β)) Σ_{i inefficient} Σ_j x_{ij} v_{ij}`. -/
theorem approx_welfare_loss_le_inefficient_winners_spread_tight (M κ β : ℝ) (hκ1 : 1 ≤ κ) (hκM : κ ≤ M) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧ (∀ i i', m i ≤ κ * m i') ∧
      I.welfare x = (1 - β) * κ ∧ I.optAllocWelfare = (2 - β) * κ - (1 - β) ∧
      (1 - β) * κ * (I.optAllocWelfare - I.welfare x) =
        (κ - (1 - β)) * ∑ i, (if ∃ j, 0 < x i j ∧
            I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then ∑ j, x i j * I.val i j else 0) := by
  sorry

end AutobidInapprox
