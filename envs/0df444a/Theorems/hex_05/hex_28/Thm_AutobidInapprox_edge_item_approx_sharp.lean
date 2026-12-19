-- Prove2me | Theorems.hex_05.hex_28.Thm_AutobidInapprox_edge_item_approx_sharp
-- name    : AutobidInapprox.edge_item_approx_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:01:11.71075+00:00
-- url     : https://prove2.me/theorems/05286c2a-6ce1-53dc-97cf-936fc7ad0e4a
-- title:
--   Edge-item lemma is sharp at $\beta=\epsilon/(1+\epsilon)$
-- statement:
--   This shows that the hypothesis $\beta(1+\epsilon)<\epsilon$ in the [edge-item lemma under approximate equilibria](p2m:theorem/4c479096-552f-51c0-aa39-edd65b0b29d7) cannot be weakened to $\beta(1+\epsilon)\le\epsilon$. That lemma is the approximate-equilibrium version (Definition 2.5, Remark 2.7) of the claim of Section 3.2 (Table 4) that the edge autobidder always wins the edge item.
--
--   Fix $\epsilon>0$ and $M\ge1$, and set $\beta=\epsilon/(1+\epsilon)$, so that $\beta(1+\epsilon)=\epsilon$. Consider the instance with three autobidders and three items whose values are
--
--   | | edge item | incumbent item | item 3 |
--   |---|---|---|---|
--   | edge autobidder $E$ | $1+\epsilon$ | $(1+\epsilon)/M$ | $0$ |
--   | incumbent autobidder | $0$ | $1$ | $0$ |
--   | label autobidder $c$ | $1/M$ | $0$ | $1$ |
--
--   with maximum multiplier $M$ and no reserve prices. It contains an edge gadget (Tables 4 and 5) with a single label autobidder $c$. Then there is a $\beta$-approximate autobidding equilibrium $(m,x)$ of this instance in which
--
--   $$
--   x_{E,\text{edge item}}=0\qquad\text{and}\qquad x_{c,\text{edge item}}=1,
--   $$
--
--   so the label autobidder takes the whole edge item away from the edge autobidder.
--
--   At the threshold $\beta=\epsilon/(1+\epsilon)$, the near-top condition allows the label autobidder's bid $M\cdot\frac1M=1$ to win against the edge autobidder's bid $1+\epsilon$, since $(1-\beta)(1+\epsilon)=1$. The label autobidder's overpayment on the edge item is covered by its surplus on a private item. The approximate-equilibrium analysis of the edge gadget therefore needs $\beta$ strictly below $\epsilon/(1+\epsilon)$.
--
--   **Formalization Note** The equilibrium uses multipliers $(1,M,M)$. The edge item and item 3 go to $c$, and the incumbent item goes to the incumbent autobidder.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Table 4 and the edge-autobidder paragraph (p. 14); Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Sharpness of the edge-item lemma under approximate equilibria** (arXiv:2602.09110v1, Table 4,
p. 14, and the claim "the edge autobidder always wins the edge item"; Definition 2.5 and
Remark 2.7). The edge-item lemma `edge_item_approx` needs `β(1 + ε) < ε`. At the boundary
`β = ε/(1 + ε)` it fails: for every `ε > 0` and `M ≥ 1` there is an instance with three autobidders
and three items containing an edge gadget (edge autobidder `0`, incumbent autobidder `1`, one label
autobidder `2`, edge item `0`, incumbent item `1`), together with an `ε/(1 + ε)`-approximate
autobidding equilibrium in which the label autobidder wins the whole edge item and the edge
autobidder gets none of it. -/
theorem edge_item_approx_sharp (ε M : ℝ) (hε : 0 < ε) (hM : 1 ≤ M) :
    ∃ (I : Instance (Fin 3) (Fin 3)) (m : Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ),
      I.M = M ∧ EdgeGadget I ε 0 1 (fun _ : Unit => (2 : Fin 3)) 0 1 ∧
      I.IsApproxEquilibrium (ε / (1 + ε)) m x ∧ x 0 0 = 0 ∧ x 2 0 = 1 := by
  sorry

end AutobidInapprox
