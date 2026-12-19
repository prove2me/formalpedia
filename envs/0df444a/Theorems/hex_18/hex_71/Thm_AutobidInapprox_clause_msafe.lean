-- Prove2me | Theorems.hex_18.hex_71.Thm_AutobidInapprox_clause_msafe
-- name    : AutobidInapprox.clause_msafe
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:59:39.028488+00:00
-- url     : https://prove2.me/theorems/1871e189-6d3f-52cf-96a7-963a97b2ab8b
-- title:
--   Safe multiplier of the clause autobidder: $m_{\mathrm{safe},C}=(1-\mu)M/(1+\epsilon)$
-- statement:
--   This theorem computes the safe multiplier of the clause autobidder in the reduction behind Theorem 4.9.
--
--   Consider the clause gadget with three autobidders and two items, with multiplier cap $M$:
--
--   | | clause item | incumbent clause item |
--   |---|---|---|
--   | clause autobidder $C$ | $1+\epsilon$ | $(1+\epsilon)/M$ |
--   | incumbent clause autobidder | $0$ | $1$ |
--   | active label autobidder | $1/M$ | $0$ |
--
--   The clause autobidder competes with the label autobidders active in its clause for the clause item (Section 4.1), and with the incumbent clause autobidder for the incumbent clause item (Table 5). Recall (Definitions 4.6 and 4.7) that the interval $[1,m]$ is *pacing dominated* for $C$ if some $m' \in (m, M]$ has the following property: whenever $C$ holds a highest bid on an item with multiplier $m'$, it also strictly outbids all other autobidders there with multiplier $1$. The safe multiplier is
--   $$
--   m_{\mathrm{safe},C} = (1-\mu)\,\sup\{m \ge 1 : [1,m] \text{ is pacing dominated}\}.
--   $$
--
--   **Statement.** Let $\epsilon > 0$ and $1+\epsilon < M$. Then
--   $$
--   m_{\mathrm{safe},C} = (1-\mu)\,\frac{M}{1+\epsilon},
--   \qquad\text{equivalently}\qquad
--   m_{\mathrm{safe},C}\cdot\frac{1+\epsilon}{M} = 1-\mu .
--   $$
--   Thus Item 2 of Definition 4.7 ($m^{(t)}_C \ge m_{\mathrm{safe},C}$) forces the clause autobidder to bid at least $1-\mu$ on the incumbent clause item in every round. The proof of Theorem 4.9 uses this to lower-bound the price the incumbent clause autobidder pays.
--
--   **Formalization Note** The instance is `Instance (Fin 3) (Fin 2)` with autobidder `0` the clause autobidder, `1` the incumbent clause autobidder and `2` one active label autobidder; item `0` is the clause item and item `1` the incumbent clause item. `msafe μ 0` is the platform definition of $m_{\mathrm{safe},C}$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9 (p. 34: m_safe,C = (1-mu) M/(1+eps)); Definitions 4.6-4.7 (p. 21); Table 5 (p. 15) and clause gadget (Section 4.1, p. 20)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Safe multiplier of the clause autobidder** (arXiv:2602.09110v1, proof of Theorem 4.9, p. 34,
with Table 5 and the clause gadget of Section 4.1, p. 20). Consider the clause autobidder `C`
(autobidder `0`), which values the clause item (item `0`) at `1 + ε` and the incumbent clause item
(item `1`) at `(1 + ε)/M`; the incumbent clause autobidder (autobidder `1`), which values only the
incumbent clause item, at `1`; and an active label autobidder (autobidder `2`), which values only the
clause item, at `1/M`. If `1 + ε < M`, then `m_{safe,C} = (1 − μ) M/(1 + ε)`; equivalently, under
Item 2 of Definition 4.7 the clause autobidder bids at least `m_{safe,C} (1 + ε)/M = 1 − μ` on the
incumbent clause item. -/
theorem clause_msafe (ε μ M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M) :
    (Instance.mk (fun i j => ![![1 + ε, (1 + ε) / M], ![0, 1], ![1 / M, 0]] i j) M (fun _ => 0)
        (fun _ _ => 0) : Instance (Fin 3) (Fin 2)).msafe μ 0 = (1 - μ) * (M / (1 + ε)) ∧
    (Instance.mk (fun i j => ![![1 + ε, (1 + ε) / M], ![0, 1], ![1 / M, 0]] i j) M (fun _ => 0)
        (fun _ _ => 0) : Instance (Fin 3) (Fin 2)).msafe μ 0 * ((1 + ε) / M) = 1 - μ := by
  sorry

end AutobidInapprox
