-- Prove2me | Theorems.hex_34.hex_82.Thm_PerishableInventory_shelf_life_asymptotics
-- name    : PerishableInventory.shelf_life_asymptotics
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T00:43:46.767113+00:00
-- url     : https://prove2.me/theorems/34827de5-643d-53d6-b934-4e4ef3510afa
-- title:
--   Theorem 2, eq. (11) (the worst extra cost of one target as shelf life grows)
-- statement:
--   Fix $h>0$, $p>0$ and $w>0$, and let $\rho=p/(p+h)$. For each shelf life $m$, take the supremum of $C_1/C^*-1$ over all demand distributions, nonnegative with finite mean, for which $C^*>0$; the distribution may depend on $m$. Then, as $m\to\infty$,
--
--   $$\sup_D\left(\frac{C_1}{C^*}-1\right)\ \sim\ \frac{w}{mh}\,\rho^m,$$
--
--   that is, the ratio of the two sides tends to one. This is the first relation in eq. (12) of Theorem 2 (Extra Cost as Shelf Life Grows). The upper bound follows from eq. (11) and $B\le C^*$. For the lower bound, the paper constructs a three-point demand distribution under which an adaptive policy can raise its stock during a run of low demands so that the run's last window, which the lower bound charges, has the largest surplus. The middle term of eq. (12), the same supremum for the adjusted target, lies between the left side and the bound of eq. (11) divided by $C^*$, so the middle term has the same asymptote, by this item and the item `adjusted_target_bound`.
--
--   **Formalization Note** The supremum is `⨆` in $\mathbb R$ over probability measures $\mu$ on $\mathbb R$ with $\mu((-\infty,0))=0$, finite mean and $C^*\ne0$, the ratio is `(menuCost μ m h p w 1 / optCost μ m h p w).toReal`, and $\sim$ is `Asymptotics.IsEquivalent atTop`. The ratios are bounded by Theorem 1, so the supremum is finite.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4.2, Theorem 2 (Extra Cost as Shelf Life Grows), eq. (12), p. 13; proof in Online Appendix B.3, Steps 3 and 4, pp. ec17-ec19.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem shelf_life_asymptotics (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w) :
    Asymptotics.IsEquivalent atTop
      (fun m : ℕ => ⨆ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : μ (Set.Iio 0) = 0)
        (_ : Integrable id μ) (_ : optCost μ m h p w ≠ 0),
          (menuCost μ m h p w 1 / optCost μ m h p w).toReal - 1)
      (fun m : ℕ => w / (m * h) * (p / (p + h)) ^ m) := by sorry

end PerishableInventory
