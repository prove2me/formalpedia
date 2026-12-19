-- Prove2me | Theorems.hex_27.hex_2d.Thm_AutobidInapprox_poa_two_tight
-- name    : AutobidInapprox.poa_two_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:34:45.396077+00:00
-- url     : https://prove2.me/theorems/272d05ae-56de-5762-a3c4-b33efb87a138
-- title:
--   The price of anarchy bound $2$ for autobidding equilibria is tight
-- statement:
--   [Proposition 2.6](p2m:theorem/a86e6a68-4e43-5a88-9d7a-4f9b092951fd) shows that the price of anarchy of autobidding equilibria is at most $2$. The overview of the paper (p. 5) notes that the interaction between the edge autobidder and the incumbent edge autobidder (Lemma 3.13) "is the simplest example establishing the tightness of the PoA of 2". This lemma exhibits that interaction as a two-autobidder, two-item instance whose equilibrium welfare approaches half the optimum.
--
--   For every $\varepsilon\in(0,1]$ there is an autobidding instance with the following properties:
--
--   1. two autobidders $A$ and $B$, two items, no reserve prices or signals, and nonnegative values $v_{A1}=1$, $v_{A2}=\varepsilon$, $v_{B1}=0$, $v_{B2}=1$;
--   2. multiplier bound $M=2/\varepsilon\ge1$;
--   3. an autobidding equilibrium $(\boldsymbol m,\boldsymbol x)$ with $m_A=M$, $m_B=1$, in which $A$ wins both items;
--   4. welfare and optimum
--   $$\mathrm{LWel}(\boldsymbol x)=1+\varepsilon,\qquad\sup_{\boldsymbol x^*}\mathrm{LWel}(\boldsymbol x^*)=2.$$
--
--   Hence $\sup_{\boldsymbol x^*}\mathrm{LWel}(\boldsymbol x^*)/\mathrm{LWel}(\boldsymbol x)=2/(1+\varepsilon)\to2$, so the constant $2$ in Proposition 2.6 cannot be improved. Autobidder $A$ gets item $1$ for free. It uses that surplus to raise its multiplier to $M$ and outbid $B$ on item $2$, which $A$ values only at $\varepsilon$: it pays $1$, which its RoS constraint $1+\varepsilon\ge1$ allows.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 1.2 (p. 5): 'this basic interaction is the simplest example establishing the tightness of the PoA of 2'; Proposition 2.6 (p. 9); Lemma 3.13 (p. 16)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
noncomputable section
open Classical

namespace AutobidInapprox
/-- **The price of anarchy bound 2 is tight** (arXiv:2602.09110v1, p. 5: the interaction of the edge
autobidder with the incumbent "is the simplest example establishing the tightness of the PoA of 2";
cf. Proposition 2.6 and Lemma 3.13). For every `ε ∈ (0, 1]` there is a plain instance with two
autobidders and two items, nonnegative values and `M ≥ 1`, having an autobidding equilibrium of
welfare `1 + ε` while the optimal welfare is `2`. -/
theorem poa_two_tight (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧ I.welfare x = 1 + ε ∧
      I.optAllocWelfare = 2 := by
  sorry
end AutobidInapprox
