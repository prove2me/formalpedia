-- Prove2me | Theorems.hex_19.hex_75.Thm_PerishableInventory_integer_demand_cost_affine
-- name    : PerishableInventory.integer_demand_cost_affine
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:28.289477+00:00
-- url     : https://prove2.me/theorems/1975e49a-a5ea-5a53-a568-d1e204add37e
-- title:
--   Online Appendix C.1: with integer demand, the cost of a fixed stock is affine between consecutive integers
-- statement:
--   Let daily demands be i.i.d. with law $\mu$, nonnegative, integer-valued and with finite mean, let the shelf life be $m\ge1$ and the costs $h>0$, $p>0$, $w\ge0$, and let $C(s)$ be the long-run average cost of ordering up to $s$ every period. Then, for every integer $k\ge0$ and every $u\in[0,1]$,
--
--   $$C(k+u)=(1-u)\,C(k)+u\,C(k+1).$$
--
--   This is the statement in Online Appendix C.1 that, with integer demand, the cost of a fixed stock is affine between consecutive integers, proved there in a footnote. It implies that some integer stock is a best fixed stock, which the fourteen-day example of Section 5 and the numerical study (Online Appendix D.1) use to restrict fixed targets to integers.
--
--   **Formalization Note** Integer-valued demand is the hypothesis $\mu(\mathbb R\setminus\mathbb Z)=0$. Demands are those of a demand environment `S`, and $C(s)$ is `avgCost S m h p w (fun _ _ => s)`, a value in $[0,\infty]$. It is finite here, since $C(s)=g(s)+wW(s)$ by Proposition 1, so the identity is stated for the real values given by `toReal`, which loses nothing. The integer $k$ is a natural number, so the identity covers every target $s=k+u\ge0$.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper (manuscript of Dec 2026, not yet posted), Online Appendix C.1 (The Fourteen-Day Example), second paragraph and its footnote; used also in Online Appendix D.1.

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem integer_demand_cost_affine (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hZ : μ (Set.range (Int.cast : ℤ → ℝ))ᶜ = 0) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (S : DemandEnv μ) (k : ℕ) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    (avgCost S m h p w (fun _ _ => (k : ℝ) + u)).toReal =
      (1 - u) * (avgCost S m h p w (fun _ _ => (k : ℝ))).toReal +
        u * (avgCost S m h p w (fun _ _ => (k : ℝ) + 1)).toReal := by sorry

end PerishableInventory
