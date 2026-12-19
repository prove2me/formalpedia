-- Prove2me | Theorems.hex_37.hex_14.Thm_AutobidInapprox_clause_gadget_welfare
-- name    : AutobidInapprox.clause_gadget_welfare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:38:17.852883+00:00
-- url     : https://prove2.me/theorems/3714b28f-cab6-5bb8-90ba-a445a9eebfdc
-- title:
--   Clause gadget welfare: equilibrium welfare $2$ versus optimum $2+\epsilon$
-- statement:
--   This theorem computes the welfare loss in the clause gadget used in the proof of Theorem 4.9. The loss is exactly $\epsilon$.
--
--   The clause gadget has the clause autobidder $C$, the incumbent clause autobidder and $k\ge1$ active label autobidders, with multiplier cap $M$:
--
--   | | clause item | incumbent clause item |
--   |---|---|---|
--   | clause autobidder $C$ | $1+\epsilon$ | $(1+\epsilon)/M$ |
--   | incumbent clause autobidder | $0$ | $1$ |
--   | each active label autobidder | $1/M$ | $0$ |
--
--   **Statement.** Let $k\ge1$, $0<\epsilon<1$ and $M\ge(1+\epsilon)/(1-\epsilon)$. Then
--
--   1. the optimal welfare is $\sup_{x^*}\mathrm{LWel}(x^*) = 2+\epsilon$, attained by giving the clause item to $C$ and the incumbent clause item to the incumbent;
--   2. there is an autobidding equilibrium $(m,x)$ of welfare exactly
--   $$
--   \mathrm{LWel}(x) = 2 ,
--   $$
--   which, repeated for any $T\ge1$ rounds, is an $(\alpha,\beta,\mu)$-approximate responsive learning sequence for all $\alpha,\beta,\mu\ge0$.
--
--   In this equilibrium the clause autobidder takes the share $y=\epsilon M/(M-1-\epsilon)$ of the incumbent clause item, which it values only at $(1+\epsilon)/M$. Its binding RoS constraint reads $y\,(1-(1+\epsilon)/M)=\epsilon$, so the welfare lost on the incumbent clause item is exactly $\epsilon$. This is the per-clause inefficiency in the welfare analysis of Theorem 4.9.
--
--   **Formalization Note** The gadget is `clauseGadget k ε M`; welfare is `Instance.welfare` and the optimum is `optAllocWelfare` (supremum over all fractional allocations).
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Table 5 (p. 15), Section 4.1 (p. 20) and the welfare analysis in the proof of Theorem 4.9 (pp. 34-36)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare of the clause gadget: the inefficiency is exactly `ε`** (arXiv:2602.09110v1, Table 5,
Section 4.1 and the welfare analysis in the proof of Theorem 4.9, pp. 15, 20, 34-36). Let `k ≥ 1`,
`0 < ε < 1` and `M ≥ (1 + ε)/(1 − ε)`. The optimal welfare of the clause gadget is `2 + ε` (the clause
item to the clause autobidder, the incumbent clause item to the incumbent), and the clause gadget
has an autobidding equilibrium which, repeated for any `T ≥ 1` rounds, is an `(α, β, μ)`-approximate
responsive learning sequence for all `α, β, μ ≥ 0`, and whose welfare is exactly `2`: the share of
the incumbent clause item captured by the clause autobidder destroys welfare exactly `ε`. -/
theorem clause_gadget_welfare (k : ℕ) (hk : 1 ≤ k) (ε M : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hM : (1 + ε) / (1 - ε) ≤ M) :
    (clauseGadget k ε M).optAllocWelfare = 2 + ε ∧
    ∃ (m : Fin (k + 2) → ℝ) (x : Fin (k + 2) → Fin 2 → ℝ),
      (clauseGadget k ε M).IsEquilibrium m x ∧ (clauseGadget k ε M).welfare x = 2 ∧
      ∀ (T : ℕ), 1 ≤ T → ∀ α β μ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ μ →
        (clauseGadget k ε M).IsResponsive T α β μ (fun _ => m) (fun _ => x) := by
  sorry

end AutobidInapprox
