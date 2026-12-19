-- Prove2me | Theorems.hex_27.hex_d7.Thm_AutobidInapprox_clause_gadget_equilibrium
-- name    : AutobidInapprox.clause_gadget_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:34:00.096325+00:00
-- url     : https://prove2.me/theorems/27d79589-5242-5b58-97e8-01e0b1a0fbce
-- title:
--   Clause gadget equilibrium: $C$ captures $y=\epsilon M/(M-1-\epsilon)$ of the incumbent item
-- statement:
--   This theorem exhibits an explicit autobidding equilibrium of the clause gadget used in the proof of Theorem 4.9 and shows that repeating it gives a responsive learning sequence.
--
--   The clause gadget has the clause autobidder $C$, the incumbent clause autobidder, and $k\ge1$ active label autobidders, with multiplier cap $M$:
--
--   | | clause item | incumbent clause item |
--   |---|---|---|
--   | clause autobidder $C$ | $1+\epsilon$ | $(1+\epsilon)/M$ |
--   | incumbent clause autobidder | $0$ | $1$ |
--   | each active label autobidder | $1/M$ | $0$ |
--
--   **Statement.** Let $k\ge1$, $0<\epsilon<1$ and $M \ge (1+\epsilon)/(1-\epsilon)$, and set
--   $$
--   y = \frac{\epsilon M}{M-1-\epsilon}\in(0,1].
--   $$
--   Consider the multipliers $m_C = M/(1+\epsilon)$, $m_{\mathrm{inc}} = 1$ and $m_l = M$ for every label autobidder. Allocate the clause item entirely to $C$, and split the incumbent clause item as $y$ to $C$ and $1-y$ to the incumbent. Then:
--
--   1. this is an autobidding equilibrium (Definition 2.1), in which the RoS constraint of $C$ binds;
--   2. for every horizon $T\ge1$ and all $\alpha,\beta,\mu\ge0$, repeating it for $T$ rounds is an $(\alpha,\beta,\mu)$-approximate responsive learning sequence (Definition 4.7).
--
--   In this equilibrium $C$ pays $1$ for the clause item (the label bids) and $1$ per unit of the incumbent clause item (the incumbent's bid). Its binding RoS constraint $(1+\epsilon) + y\,(1+\epsilon)/M = 1 + y$ determines the share $y$ it captures. As $M\to\infty$ this share tends to $\epsilon$, the inefficiency the welfare analysis of Theorem 4.9 accounts for. The multipliers dominate the safe multipliers $(1-\mu)M/(1+\epsilon)$, $0$ and $(1-\mu)M$, so Item 2 of Definition 4.7 holds.
--
--   **Formalization Note** The gadget is `clauseGadget k ε M : Instance (Fin (k + 2)) (Fin 2)` (autobidder `0` = $C$, `1` = incumbent, others = labels; item `0` = clause item). The equilibrium notion is `IsEquilibrium` and the responsive sequence is `IsResponsive T α β μ (fun _ => m) (fun _ => x)`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Table 5 (p. 15), Section 4.1 clause item (p. 20), Definition 2.1 (p. 8), Definition 4.7 (p. 21) and the proof of Theorem 4.9 (pp. 34-36)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget

noncomputable section
open Classical

namespace AutobidInapprox

/-- **An equilibrium of the clause gadget, and a responsive learning sequence** (arXiv:2602.09110v1,
Table 5, Section 4.1 and the proof of Theorem 4.9, pp. 15, 20, 34-36). Let `k ≥ 1` label
autobidders be active in the clause, `0 < ε < 1` and `M ≥ (1 + ε)/(1 − ε)`, and put
`y = εM/(M − 1 − ε) ∈ (0, 1]`. With multipliers `M/(1 + ε)` for the clause autobidder, `1` for the
incumbent clause autobidder and `M` for every label autobidder, the allocation giving the clause
item to the clause autobidder and splitting the incumbent clause item as `y` (clause autobidder) and
`1 − y` (incumbent) is an autobidding equilibrium; the clause autobidder's RoS constraint is binding.
These multipliers are at least the safe multipliers, so repeating this equilibrium for `T ≥ 1`
rounds is an `(α, β, μ)`-approximate responsive learning sequence (Definition 4.7) for all
`α, β, μ ≥ 0`. -/
theorem clause_gadget_equilibrium (k : ℕ) (hk : 1 ≤ k) (ε M : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hM : (1 + ε) / (1 - ε) ≤ M) :
    ∃ (m : Fin (k + 2) → ℝ) (x : Fin (k + 2) → Fin 2 → ℝ),
      (clauseGadget k ε M).IsEquilibrium m x ∧ x 0 0 = 1 ∧ x 0 1 = ε * M / (M - 1 - ε) ∧
      x 1 1 = 1 - ε * M / (M - 1 - ε) ∧
      ∀ (T : ℕ), 1 ≤ T → ∀ α β μ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ μ →
        (clauseGadget k ε M).IsResponsive T α β μ (fun _ => m) (fun _ => x) := by
  sorry

end AutobidInapprox
