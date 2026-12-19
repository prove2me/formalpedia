-- Prove2me | Theorems.hex_3e.hex_78.Thm_AutobidInapprox_clause_gadget_equilibrium_share_sharp
-- name    : AutobidInapprox.clause_gadget_equilibrium_share_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:40:59.586271+00:00
-- url     : https://prove2.me/theorems/3e78510f-bb40-57cd-9f71-54155a294f14
-- title:
--   Sharp equilibrium form of (19): $(1-(1+\epsilon)/M)\,x_C\ge 1+\epsilon-p_C$, attained
-- statement:
--   This theorem gives the exact form of the equilibrium version of inequality (19) in the proof of Theorem 4.9, and shows that it cannot be improved.
--
--   The clause gadget has the clause autobidder $C$, the incumbent clause autobidder and $k\ge1$ active label autobidders, with multiplier cap $M$:
--
--   | | clause item | incumbent clause item |
--   |---|---|---|
--   | clause autobidder $C$ | $1+\epsilon$ | $(1+\epsilon)/M$ |
--   | incumbent clause autobidder | $0$ | $1$ |
--   | each active label autobidder | $1/M$ | $0$ |
--
--   **Statement.** Let $k\ge1$, $0<\epsilon<1$ and $M>(1+\epsilon)/(1-\epsilon)$. Write $x_C$ for the clause autobidder's share of the incumbent clause item and $p_C$ for the price it pays for its clause item.
--
--   1. In every autobidding equilibrium (Definition 2.1), $x_C=1$ or
--   $$
--   \Big(1-\frac{1+\epsilon}{M}\Big)\,x_C \ge 1+\epsilon-p_C .
--   $$
--   2. There is an autobidding equilibrium with $x_C<1$ in which equality holds. It is the safe-multiplier equilibrium of `clause_gadget_equilibrium`, with $p_C=1$ and $x_C=\epsilon M/(M-1-\epsilon)$.
--
--   So the share bound $x_C\ge1+\epsilon-p_C$ of `clause_gadget_equilibrium_share` is tight up to the factor $1-(1+\epsilon)/M$. That factor cannot be dropped.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9 (pp. 34-36), inequality (19); Table 5 (p. 15); Definition 2.1 (p. 8)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Sharp equilibrium form of (19) in the clause gadget** (arXiv:2602.09110v1, proof of
Theorem 4.9, pp. 34-36, inequality (19)). In the clause gadget (Table 5) with `k ≥ 1` active label
autobidders, `0 < ε < 1` and `M > (1 + ε)/(1 − ε)`:
1. in every autobidding equilibrium, the clause autobidder's share `x_{C,1}` of the incumbent clause
   item satisfies `x_{C,1} = 1` or `(1 − (1 + ε)/M)·x_{C,1} ≥ 1 + ε − p_C`, where `p_C` is its price
   for the clause item;
2. this bound is attained with equality by an equilibrium with `x_{C,1} < 1`. -/
theorem clause_gadget_equilibrium_share_sharp (k : ℕ) (hk : 1 ≤ k) (ε M : ℝ) (hε : 0 < ε)
    (hε1 : ε < 1) (hM : (1 + ε) / (1 - ε) < M) :
    (∀ (m : Fin (k + 2) → ℝ) (x : Fin (k + 2) → Fin 2 → ℝ),
      (clauseGadget k ε M).IsEquilibrium m x →
        x 0 1 = 1 ∨ 1 + ε - (clauseGadget k ε M).price m 0 0 ≤ (1 - (1 + ε) / M) * x 0 1) ∧
    ∃ (m : Fin (k + 2) → ℝ) (x : Fin (k + 2) → Fin 2 → ℝ),
      (clauseGadget k ε M).IsEquilibrium m x ∧ x 0 1 < 1 ∧
        (1 - (1 + ε) / M) * x 0 1 = 1 + ε - (clauseGadget k ε M).price m 0 0 := by
  sorry

end AutobidInapprox
