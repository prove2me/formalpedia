-- Prove2me | Theorems.hex_0c.hex_1e.Thm_AutobidInapprox_edge_price_approx_sharp
-- name    : AutobidInapprox.edge_price_approx_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:33:47.19855+00:00
-- url     : https://prove2.me/theorems/0c1e04a2-8e95-5d87-b02d-df7dd8aae600
-- title:
--   Edge payment $1-\beta$ is attained under $\beta$-approximate equilibria
-- statement:
--   This shows that the lower bound in the [edge-price lemma under approximate equilibria](p2m:theorem/153962b8-eb3e-5a2d-b5f9-360d5a521cd7) is attained. That lemma says that if some label autobidder of an edge has a high multiplier, $m_{e,\sigma}\ge(1-\beta)M$, then in every $\beta$-approximate equilibrium (Definition 2.5, Remark 2.7) the edge autobidder pays at least $1-\beta$ for its edge item. For exact equilibria (Table 4, bounds (7)-(8)) the payment is exactly $1$.
--
--   Let $0\le\beta<1$, $\epsilon>0$, $M\ge1+\epsilon$ and $(1-\beta)M\ge1$, and assume
--
--   $$
--   \epsilon+2\beta-\beta^2\ \le\ 1-\beta-\frac{1+\epsilon}M .
--   $$
--
--   Consider the instance with three autobidders and two items, maximum multiplier $M$, no reserve prices, and values
--
--   | | edge item | incumbent item |
--   |---|---|---|
--   | edge autobidder $E$ | $1+\epsilon$ | $(1+\epsilon)/M$ |
--   | incumbent autobidder | $0$ | $1$ |
--   | label autobidder $c$ | $1/M$ | $0$ |
--
--   It contains an edge gadget (Tables 4 and 5) with one label autobidder. Then there is a $\beta$-approximate autobidding equilibrium with $m_c=(1-\beta)M$ in which the edge autobidder wins the whole edge item and pays exactly
--
--   $$
--   x_{E,e}\,p_e\ =\ 1-\beta .
--   $$
--
--   So the revenue lower bound $(1-\beta)$ per satisfied edge used in the approximate versions of (8) cannot be improved.
--
--   **Formalization Note** The multipliers are $(M/(1+\epsilon),1,(1-\beta)M)$. The edge autobidder also takes a share $X=(\epsilon+2\beta-\beta^2)/(1-\beta-(1+\epsilon)/M)$ of the incumbent item, which makes its RoS constraint tight.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Table 4 and revenue bounds (7)-(8) (pp. 14-15); Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **The edge-price lower bound `1 − β` is attained** (arXiv:2602.09110v1, Table 4 and revenue
bounds (7)-(8), pp. 14-15; Definition 2.5 and Remark 2.7). `edge_price_approx` shows that the edge
autobidder pays at least `1 − β` for its edge item whenever some label autobidder has
`m_{e,σ} ≥ (1 − β) M`. This is attained: for `0 ≤ β < 1`, `ε > 0`, `M ≥ 1 + ε`, `(1 − β) M ≥ 1` and
`ε + 2β − β² ≤ 1 − β − (1 + ε)/M`, there is an instance with three autobidders and two items
containing an edge gadget (edge autobidder `0`, incumbent autobidder `1`, one label autobidder `2`
with `m_2 = (1 − β) M`, edge item `0`, incumbent item `1`) and a `β`-approximate autobidding
equilibrium in which the edge autobidder wins the whole edge item and pays exactly `1 − β` for it. -/
theorem edge_price_approx_sharp (ε β M : ℝ) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hM : 1 + ε ≤ M) (hM1 : 1 ≤ (1 - β) * M)
    (hD : ε + 2 * β - β ^ 2 ≤ 1 - β - (1 + ε) / M) :
    ∃ (I : Instance (Fin 3) (Fin 2)) (m : Fin 3 → ℝ) (x : Fin 3 → Fin 2 → ℝ),
      I.M = M ∧ EdgeGadget I ε 0 1 (fun _ : Unit => (2 : Fin 3)) 0 1 ∧
      I.IsApproxEquilibrium β m x ∧ m 2 = (1 - β) * M ∧
      x 0 0 * I.highestOther m 0 0 = 1 - β := by
  sorry

end AutobidInapprox
