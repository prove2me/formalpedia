-- Prove2me | solution 1 for PerishableInventory.three_halves_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-11-25T03:03:23.47473+00:00
-- url     : https://prove2.me/submissions/55d99425-33e8-4fef-bacc-bffeaa22a939

import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Theorems.hex_40.hex_3a.Thm_PerishableInventory_expiry_price_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w)
    (hwm : w ≤ Real.exp 1 / (3 - Real.exp 1) * (m * h)) :
    menuCost μ m h p w 1 ≤ ENNReal.ofReal (3 / 2) * optCost μ m h p w := by
  refine le_trans (expiry_price_bound μ hμ hint m hm h p w hh hp hw) ?_
  have he1 : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : 0 < (m : ℝ) * h := mul_pos (by linarith) hh
  have hD : 0 < Real.exp 1 * m * h + (Real.exp 1 - 1) * w := by
    have h1 : 0 < Real.exp 1 * m * h := by rw [mul_assoc]; exact mul_pos (Real.exp_pos 1) hA
    have h2 : 0 ≤ (Real.exp 1 - 1) * w := mul_nonneg (by linarith) hw
    linarith
  have h3e : (0 : ℝ) < 3 - Real.exp 1 := by linarith
  have h3ne : (3 : ℝ) - Real.exp 1 ≠ 0 := h3e.ne'
  have hkey : Real.exp 1 * (m * h + w) / (Real.exp 1 * m * h + (Real.exp 1 - 1) * w) ≤ 3 / 2 := by
    rw [div_le_iff₀ hD]
    have h1 := mul_le_mul_of_nonneg_right hwm h3e.le
    have h2 : Real.exp 1 / (3 - Real.exp 1) * (m * h) * (3 - Real.exp 1) =
        Real.exp 1 * (m * h) := by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ h3ne]
    nlinarith
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hkey) _
