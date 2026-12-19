-- Prove2me | Theorems.hex_1a.hex_c2.Thm_AutobidInapprox_approx_welfare_loss_le_inefficient_winners_value_ratio_tight
-- name    : AutobidInapprox.approx_welfare_loss_le_inefficient_winners_value_ratio_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:58:48.262939+00:00
-- url     : https://prove2.me/theorems/1ac2a9e0-a4fb-55c2-8ca2-e2a5172789df
-- title:
--   The approximate inefficient-winners value-ratio bound $(1-\beta)\rho(\mathrm{OPT}-\mathrm{Wel})\le(\rho-1)\mathrm{Wel}_{\mathrm{ineff}}$ is tight
-- statement:
--   This result shows that the value-ratio inefficient-winners bound for approximate autobidding equilibria is attained with equality.
--
--   The bound concerns a $\beta$-approximate equilibrium on an instance whose positive values on each item are within a factor $\rho\ge1$ of each other: $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$. Call an autobidder $i$ *inefficient* if it wins a positive fraction of an item it does not value most. The bound reads
--
--   $$
--   (1-\beta)\,\rho\,(\mathrm{OPT}-\mathrm{Wel})\le(\rho-1)\sum_{i\ \text{inefficient}}\sum_j x_{ij}v_{ij}.
--   $$
--
--   **Claim.** Let $\beta\in[0,1)$, let $\rho$ satisfy $(1-\beta)\rho\ge1$, and let the cap satisfy $M\ge(1-\beta)\rho$. Then there is a valid instance without reserve prices, with two autobidders and two items and value ratio $\rho$, together with a $\beta$-approximate autobidding equilibrium $x$, such that
--
--   1. $\mathrm{Wel}(x)=(1-\beta)^2\rho$;
--   2. $\mathrm{OPT}=(2-\beta)(1-\beta)\rho-(1-\beta)$;
--   3. the inequality above holds with equality.
--
--   So the constant $\rho-1$ cannot be lowered in this range of parameters.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The approximate inefficient-winners value-ratio bound is tight** (Definition 2.5, p. 9, and
the argument of Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of
arXiv:2602.09110v1). For every `β ∈ [0, 1)`, every value ratio `ρ` with `(1 - β) ρ ≥ 1` and every
cap `M ≥ (1 - β) ρ` there is a valid no-reserve instance with two autobidders and two items whose
positive values on each item are within a factor `ρ` of each other (`v_{i'j} ≤ ρ v_{ij}` whenever
`v_{ij} > 0`), and a `β`-approximate autobidding equilibrium `x` of welfare `(1 - β)² ρ`, with
optimal welfare `(2 - β)(1 - β) ρ - (1 - β)`, for which
`(1 - β) ρ (OPT - Wel(x)) = (ρ - 1) Σ_{i inefficient} Σ_j x_{ij} v_{ij}`. -/
theorem approx_welfare_loss_le_inefficient_winners_value_ratio_tight (M ρ β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hρ1 : 1 ≤ (1 - β) * ρ)
    (hρM : (1 - β) * ρ ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧
      I.welfare x = (1 - β) ^ 2 * ρ ∧ I.optAllocWelfare = (2 - β) * (1 - β) * ρ - (1 - β) ∧
      (1 - β) * ρ * (I.optAllocWelfare - I.welfare x) =
        (ρ - 1) * ∑ i, (if ∃ j, 0 < x i j ∧
            I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then ∑ j, x i j * I.val i j else 0) := by
  sorry

end AutobidInapprox
