-- Prove2me | Theorems.hex_43.hex_fe.Thm_PerishableInventory_newsvendor_target_optimal_iff
-- name    : PerishableInventory.newsvendor_target_optimal_iff
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T02:18:03.555382+00:00
-- url     : https://prove2.me/theorems/43feb594-163f-4199-8dce-566dfb786951
-- title:
--   Theorem 2 (optimality of the newsvendor target)
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demands $D_0,D_1,\dots$ with law $\mu$ and finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), let $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ be the newsvendor target and suppose $z^*>0$. Let $C(z^*)$ be the expected long-run average cost of ordering up to $z^*$ every period, $C^*$ the unrestricted optimum, and $b(z^*)$ the long-run fraction of periods in which some units expire when the store always orders up to $z^*$. Let $Z=D_0+\cdots+D_{m-1}$ be the demand over one shelf life. Then:
--
--   1. The fixed target $z^*$ attains the unrestricted optimum if and only if the net shortage saving of its last unit covers the expected expiry charge:
--   $$C(z^*)=C^*\iff p-(p+h)\,\mathbb P(D<z^*)\ge w\,b(z^*).$$
--   2. The following condition, which uses only the distributions of $D$ and $Z$, suffices for optimality:
--   $$p-(p+h)\,\mathbb P(D<z^*)\ge w\,\mathbb P(Z<z^*)\implies C(z^*)=C^*.$$
--
--   The rate $p-(p+h)\mathbb P(D<z^*)$ is the shortage cost saved by the last unit of the target, net of its holding cost. The theorem gives an exact test for when tracking ages has no value at all.
--
--   **Formalization Note** The statement is made in an arbitrary demand environment `S`, in which $b(z^*)$ is `expiryFrequency S m z`, defined as $\limsup_n n^{-1}\sum_{t<n}\mathbb P(E_t>0)$ under the constant target $z^*$, and $\mathbb P(Z<z^*)$ is computed from the environment's demands $D_0,\dots,D_{m-1}$. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
--
--   In the current version of the paper, this result is Theorem 3; the item title keeps its earlier number.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4.4, Theorem 3 (Optimality of the Newsvendor Target) and condition (14), pp. 15-16; b(z*) defined on p. 15; proof in Online Appendix B.5, pp. ec20-ec21.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem newsvendor_target_optimal_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w)
    (hz : 0 < nvTarget μ h p) (S : DemandEnv μ) :
    (avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w ↔
        w * (expiryFrequency S m (nvTarget μ h p)).toReal ≤
          p - (p + h) * (μ (Set.Iio (nvTarget μ h p))).toReal) ∧
      (w * (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω < nvTarget μ h p}).toReal ≤
          p - (p + h) * (μ (Set.Iio (nvTarget μ h p))).toReal →
        avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w) := by sorry

end PerishableInventory
