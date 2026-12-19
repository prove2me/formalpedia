-- Prove2me | Theorems.hex_26.hex_88.Thm_AutobidInapprox_clause_msafe_general
-- name    : AutobidInapprox.clause_msafe_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:22:50.319485+00:00
-- url     : https://prove2.me/theorems/2688b461-505b-5ddd-9d86-693322dec5a7
-- title:
--   $m_{\mathrm{safe},C}=(1-\mu)M/(1+\epsilon)$ for any number of active labels
-- statement:
--   This theorem establishes the formula $m_{\mathrm{safe},C} = (1-\mu)M/(1+\epsilon)$, stated in the proof of Theorem 4.9, for a clause with any number of active label autobidders.
--
--   Consider the clause gadget with $k \ge 0$ active label autobidders. The clause autobidder $C$ values the clause item at $1+\epsilon$ and the incumbent clause item at $(1+\epsilon)/M$. The incumbent clause autobidder values only the incumbent clause item, at $1$. Each of the $k$ label autobidders values only the clause item, at $1/M$. Recall (Definitions 4.6-4.7) that
--   $$
--   m_{\mathrm{safe},C} = (1-\mu)\,\sup\{m\ge1 : [1,m]\ \text{is pacing dominated for } C\}.
--   $$
--
--   **Statement.** If $\epsilon>0$ and $1+\epsilon<M$, then for every $k\ge0$
--   $$
--   m_{\mathrm{safe},C} = (1-\mu)\frac{M}{1+\epsilon},
--   \qquad
--   m_{\mathrm{safe},C}\cdot\frac{1+\epsilon}{M} = 1-\mu .
--   $$
--
--   So the safe multiplier does not depend on how many label autobidders are active in the clause. Under Item 2 of Definition 4.7 the clause autobidder always bids at least $1-\mu$ on the incumbent clause item, as used in the proof of Theorem 4.9. This generalizes the single-label case `clause_msafe`.
--
--   **Formalization Note** The gadget is the platform definition `clauseGadget k ε M : Instance (Fin (k + 2)) (Fin 2)` (autobidder `0` = clause autobidder, `1` = incumbent, `2, …, k+1` = labels; item `0` = clause item, `1` = incumbent clause item).
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9 (p. 34); Definitions 4.6-4.7 (pp. 20-21); Section 4.1 clause item (p. 20); Table 5 (p. 15)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Safe multiplier of the clause autobidder, any number of active labels**
(arXiv:2602.09110v1, proof of Theorem 4.9, p. 34: "`m_{safe,C} = (1 − μ) M/(1 + ε)`"). In the clause
gadget with `k ≥ 0` active label autobidders and `1 + ε < M`, the safe multiplier of the clause
autobidder is `(1 − μ) M/(1 + ε)`, so under Item 2 of Definition 4.7 it bids at least `1 − μ` on
the incumbent clause item. -/
theorem clause_msafe_general (k : ℕ) (ε μ M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M) :
    (clauseGadget k ε M).msafe μ 0 = (1 - μ) * (M / (1 + ε)) ∧
      (clauseGadget k ε M).msafe μ 0 * ((1 + ε) / M) = 1 - μ := by
  sorry

end AutobidInapprox
