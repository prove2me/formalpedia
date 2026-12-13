-- Prove2me | solution 1 for PerishableInventory.three_halves_guarantee_root
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:52:18.560196+00:00
-- url     : https://prove2.me/submissions/317da8d5-7674-4bb4-9c4b-a10bfb0e91c1

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Theorems.hex_a6.hex_40.Thm_PerishableInventory_expiry_cost_shelf_life_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

/-- Sketch: the second bound of Proposition 3, C1 ≤ ((m h + w)/(m h + (1 - x) w)) C*, and
w (3x - 1) ≤ m h make the factor at most 3/2. -/
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hψ : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = 1) (hwm : w * (3 * x - 1) ≤ m * h) :
    menuCost μ m h p w 1 ≤ ENNReal.ofReal (3 / 2) * optCost μ m h p w := by
  have hP := (expiry_cost_shelf_life_bound μ hμ hint m hm h p w hh hp hw x hx0 hx1 hψ _ rfl).2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmh : (0 : ℝ) < m * h := mul_pos hm0 hh
  have hD : (0 : ℝ) < m * h + (1 - x) * w := by
    have : 0 ≤ (1 - x) * w := mul_nonneg (by linarith) hw
    linarith
  have hfac : (m * h + w) / (m * h + (1 - x) * w) ≤ 3 / 2 := by
    rw [div_le_iff₀ hD]
    nlinarith
  calc menuCost μ m h p w 1
      ≤ ENNReal.ofReal ((m * h + w) / (m * h + (1 - x) * w)) * optCost μ m h p w := hP
    _ ≤ ENNReal.ofReal (3 / 2) * optCost μ m h p w := by
        gcongr ENNReal.ofReal ?_ * _
