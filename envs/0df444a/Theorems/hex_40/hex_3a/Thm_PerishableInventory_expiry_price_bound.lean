-- Prove2me | Theorems.hex_40.hex_3a.Thm_PerishableInventory_expiry_price_bound
-- name    : PerishableInventory.expiry_price_bound
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T02:14:35.61753+00:00
-- url     : https://prove2.me/theorems/403adf03-690d-4e55-9736-cdc89a9a8d22
-- title:
--   Proposition 3 (expiration cost relative to lifetime holding cost)
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demand with finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), the best base-stock cost $C_1$ and the unrestricted optimum $C^*$ satisfy
--
--   $$C_1\le\frac{e\,(mh+w)}{e\,mh+(e-1)\,w}\;C^*.$$
--
--   The factor compares the expiry charge $w$ with $mh$, the holding cost of a unit kept for its entire life. It equals $1$ when $w=0$, increases to $e/(e-1)$ as $w/(mh)\to\infty$, and equals $2e/(2e-1)\approx1.225$ when $w=mh$.
--
--   **Formalization Note** $C_1$ is `menuCost μ m h p w 1` and $C^*$ is `optCost μ m h p w`, both in $[0,\infty]$; the factor is a positive real number embedded with `ENNReal.ofReal`. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
--
--   In the current version of the paper, Proposition 3 (Expiry Cost and Shelf Life) gives the smaller factor $(mh+w)/(mh+(1-x_\star)w)$, together with a bound that uses the shelf-life term of Theorem 2; see the item `expiry_cost_shelf_life_bound`. This item keeps the earlier factor, which equals $(mh+w)/(mh+(1-e^{-1})w)$ and follows from the current one because $x_\star<1/e$.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4.3, Proposition 3 (Expiry Cost and Shelf Life), eq. (13), p. 14, of which this is the earlier form with 1/e in place of x_star.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem expiry_price_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) :
    menuCost μ m h p w 1 ≤
      ENNReal.ofReal (Real.exp 1 * (m * h + w) / (Real.exp 1 * m * h + (Real.exp 1 - 1) * w)) *
        optCost μ m h p w := by sorry

end PerishableInventory
