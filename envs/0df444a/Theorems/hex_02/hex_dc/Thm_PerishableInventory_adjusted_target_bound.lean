-- Prove2me | Theorems.hex_02.hex_dc.Thm_PerishableInventory_adjusted_target_bound
-- name    : PerishableInventory.adjusted_target_bound
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T00:43:46.55504+00:00
-- url     : https://prove2.me/theorems/02dc5e3c-e1cd-5142-a82a-d32eb7bbe650
-- title:
--   Theorem 2, eq. (10) (the extra cost of the adjusted target for every shelf life)
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demand with law $\mu$ and finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), let $\rho=p/(p+h)$ be the critical ratio, $Z=D_0+\cdots+D_{m-1}$ the demand over one shelf life, and
--
--   $$\lambda_m=\frac{1-\rho}{1-\rho^m},\qquad s_{\rm adj}=\inf\{s\ge0:(p+h)\,\mathbb P(D\le s)+\lambda_m w\,\mathbb P(Z\le s)\ge p\},$$
--
--   the adjusted target of eq. (10). Then
--
--   $$0\le C_1-C^*\le C(s_{\rm adj})-C^*\le\frac{wB}{mh}\,\rho^m\,\frac{1-\rho^{m-1}}{1-\rho^m},$$
--
--   where $C(s)$ is the long-run average cost of the base stock $s$, $C_1$ the best base-stock cost, $C^*$ the unrestricted optimum and $B$ the newsvendor cost. This is eq. (11), the bound for every shelf life in Theorem 2 (Extra Cost as Shelf Life Grows). For $m=1$ the right side is zero, so the adjusted target is optimal. The paper proves $C^*\ge\min_{0\le y\le z^*}\{g(y)+\lambda_m w\,\mathbb E(y-Z)^+\}$ by selecting disjoint windows within runs of low demands, and bounds $C(s_{\rm adj})$ by bounding the expected gain from moving these windows.
--
--   **Formalization Note** The target $s_{\rm adj}$ is passed with its defining equation, and $\mathbb P(Z\le s)$ is computed from the demands $D_0,\dots,D_{m-1}$ of a demand environment `S`, as in `additiveTarget`; its value does not depend on the environment. $C(s_{\rm adj})$ is `avgCost S m h p w (fun _ _ => sAdj)`. The inequality $0\le C_1-C^*$ holds by truncation in $[0,\infty]$ and is not stated. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4.2, eq. (10) and Theorem 2 (Extra Cost as Shelf Life Grows), eq. (11), p. 13; proof in Online Appendix B.3, Steps 1 and 2, pp. ec14-ec17.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem adjusted_target_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (sAdj : ℝ)
    (hsAdj : sAdj = sInf {s : ℝ | 0 ≤ s ∧ p ≤ (p + h) * (μ (Set.Iic s)).toReal +
      (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
        (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal}) :
    menuCost μ m h p w 1 - optCost μ m h p w
        ≤ avgCost S m h p w (fun _ _ => sAdj) - optCost μ m h p w ∧
      avgCost S m h p w (fun _ _ => sAdj) - optCost μ m h p w
        ≤ ENNReal.ofReal (w * nvCost μ h p / (m * h) * (p / (p + h)) ^ m *
            ((1 - (p / (p + h)) ^ (m - 1)) / (1 - (p / (p + h)) ^ m))) := by sorry

end PerishableInventory
