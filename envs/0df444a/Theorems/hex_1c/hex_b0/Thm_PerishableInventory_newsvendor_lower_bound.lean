-- Prove2me | Theorems.hex_1c.hex_b0.Thm_PerishableInventory_newsvendor_lower_bound
-- name    : PerishableInventory.newsvendor_lower_bound
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T01:19:10.337466+00:00
-- url     : https://prove2.me/theorems/1cb0f031-8b55-470e-a3ae-aa7e724934c9
-- title:
--   Every policy pays at least the newsvendor cost ($B\le O$)
-- statement:
--   Let the daily demands $D_0,D_1,\dots$ be i.i.d. with law $\mu$, nonnegative and with finite mean, let the shelf life be $m\ge1$, and let the costs be $h>0$, $p>0$ and $w\ge0$. Let $g(y)=h\,\mathbb E(y-D)^++p\,\mathbb E(D-y)^+$, let $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ be the newsvendor target, and let $B=g(z^*)$ be the one-period newsvendor cost. Then the unrestricted optimum $C^*$, the lowest expected long-run average cost of any policy (including policies that use the ages of all units on hand, all past demands and independent randomization), satisfies
--
--   $$B\le C^*.$$
--
--   The reason given in the paper is that each period's demand is independent of the stock chosen before it, so every policy incurs expected holding and lost-sales cost of at least $B$ per period, and expiry charges are nonnegative.
--
--   **Formalization Note** $B$ is `nvCost μ h p`, embedded in $[0,\infty]$ with `ENNReal.ofReal`, and $C^*$ is `optCost μ m h p w`. Together with $C^*\le C_K$, which holds by definition, this inequality makes the truncated differences in $[0,\infty]$ used in the Lean statements of Theorem 1, Theorem 4 and the block bounds equal to the ordinary differences. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 3 (model), p. 7, where every policy is shown to incur expected holding and lost-sales cost of at least B per period.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem newsvendor_lower_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) :
    ENNReal.ofReal (nvCost μ h p) ≤ optCost μ m h p w := by sorry

end PerishableInventory
