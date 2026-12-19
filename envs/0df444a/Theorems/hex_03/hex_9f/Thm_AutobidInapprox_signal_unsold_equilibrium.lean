-- Prove2me | Theorems.hex_03.hex_9f.Thm_AutobidInapprox_signal_unsold_equilibrium
-- name    : AutobidInapprox.signal_unsold_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:52:09.635703+00:00
-- url     : https://prove2.me/theorems/039f3ace-925f-5b68-9309-b593c3ce2f4a
-- title:
--   A signal equal to the value can leave an item unsold at equilibrium
-- statement:
--   Remark 2.2 says that a reserve price "can be thought of as having an additional autobidder bidding at that fixed price", and Definition 3.16 uses $\gamma$-approximate signals $\mathrm{sig}_{ij}\in[\gamma v_{ij},v_{ij}]$ as reserve prices. When a signal equals the value, the real autobidder and the fictitious reserve bidder can tie. The tie may then be resolved in favor of the reserve, leaving the item unsold.
--
--   For every $\gamma\le1$ there is an autobidding instance with the following properties:
--
--   1. one autobidder and one item, value $v=1$, multiplier bound $M=2$, no item reserve price, and signal $\mathrm{sig}=1\in[\gamma,1]$;
--   2. an autobidding equilibrium with multiplier $m=1$ and allocation $x=0$: the autobidder bids $1$, exactly its reserve, and the item stays unsold;
--   3. that equilibrium has welfare $\mathrm{LWel}(\boldsymbol x)=0$, while the optimal welfare is $\sup_{\boldsymbol x^*}\mathrm{LWel}(\boldsymbol x^*)=1$.
--
--   All equilibrium conditions hold: RoS and maximal pacing hold trivially with zero value and zero payment, and the unsold item is allowed because the only highest bid does not exceed its positive reserve. Hence the [$2-\gamma$ price-of-anarchy bound](p2m:theorem/fb109bc1-f49a-579c-85b8-a89149f69eaa) needs its hypothesis that every item is fully allocated: without it, the price of anarchy under signal reserves is unbounded.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Remark 2.2 (p. 8) and Definition 3.16 (p. 17); complements the 2 - gamma PoA bound recalled on p. 18

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals
noncomputable section
open Classical

namespace AutobidInapprox
/-- **A signal equal to the value can leave an item unsold** (arXiv:2602.09110v1, Definition 3.16 and
Remark 2.2: a reserve price acts as an additional bidder bidding that fixed price). For every
`γ ≤ 1` there is an instance with one autobidder and one item, value `1`, no item reserve price and
a `γ`-approximate signal `sig = 1`, with an autobidding equilibrium in which the item stays unsold:
its welfare is `0` while the optimal welfare is `1`. Hence the full-allocation hypothesis of the
`2 − γ` price-of-anarchy bound (`signal_poa`) cannot be dropped. -/
theorem signal_unsold_equilibrium (γ : ℝ) (hγ : γ ≤ 1) :
    ∃ (I : Instance (Fin 1) (Fin 1)) (m : Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ),
      I.Valid ∧ (∀ j, I.reserve j = 0) ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧
      I.welfare x = 0 ∧ I.optAllocWelfare = 1 := by
  sorry
end AutobidInapprox
