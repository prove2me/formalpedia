-- Prove2me | Theorems.hex_0b.hex_47.Thm_AutobidInapprox_approx_welfare_loss_le_inefficient_winners_cap_tight
-- name    : AutobidInapprox.approx_welfare_loss_le_inefficient_winners_cap_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:53:40.474439+00:00
-- url     : https://prove2.me/theorems/0b475a53-9f83-5c0a-80af-c9971963a60f
-- title:
--   The approximate inefficient-winners cap bound $(1-\beta)M(\mathrm{OPT}-\mathrm{Wel})\le(M-1+\beta)\mathrm{Wel}_{\mathrm{ineff}}$ is tight
-- statement:
--   This result shows that the inefficient-winners cap bound for approximate autobidding equilibria is attained with equality.
--
--   The bound concerns a $\beta$-approximate equilibrium on an instance with cap $M$. Call an autobidder $i$ *inefficient* if it wins a positive fraction of an item it does not value most. The bound reads
--
--   $$
--   (1-\beta)\,M\,(\mathrm{OPT}-\mathrm{Wel})\le\bigl(M-(1-\beta)\bigr)\sum_{i\ \text{inefficient}}\sum_j x_{ij}v_{ij}.
--   $$
--
--   **Claim.** For every cap $M\ge1$ and every $\beta\in[0,1)$ there is a valid instance without reserve prices, with two autobidders and two items, together with a $\beta$-approximate autobidding equilibrium $x$, such that
--
--   1. $\mathrm{Wel}(x)=(1-\beta)M$;
--   2. $\mathrm{OPT}=(2-\beta)M-(1-\beta)$;
--   3. the inequality above holds with equality.
--
--   So the constant $M-(1-\beta)$ cannot be lowered for any pair $(M,\beta)$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The approximate inefficient-winners cap bound is tight** (Definition 2.5, p. 9, and the
argument of Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of arXiv:2602.09110v1).
For every cap `M ≥ 1` and every `β ∈ [0, 1)` there is a valid no-reserve instance with two
autobidders and two items and a `β`-approximate autobidding equilibrium `x` of welfare `(1 - β) M`,
with optimal welfare `(2 - β) M - (1 - β)`, for which
`(1 - β) M (OPT - Wel(x)) = (M - (1 - β)) Σ_{i inefficient} Σ_j x_{ij} v_{ij}`. -/
theorem approx_welfare_loss_le_inefficient_winners_cap_tight (M β : ℝ) (hM : 1 ≤ M) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧
      I.welfare x = (1 - β) * M ∧ I.optAllocWelfare = (2 - β) * M - (1 - β) ∧
      (1 - β) * I.M * (I.optAllocWelfare - I.welfare x) =
        (I.M - (1 - β)) * ∑ i, (if ∃ j, 0 < x i j ∧
            I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then ∑ j, x i j * I.val i j else 0) := by
  sorry

end AutobidInapprox
