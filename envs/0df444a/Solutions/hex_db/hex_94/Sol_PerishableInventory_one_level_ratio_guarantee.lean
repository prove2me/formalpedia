-- Prove2me | solution 1 for PerishableInventory.one_level_ratio_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-11-25T03:03:21.580491+00:00
-- url     : https://prove2.me/submissions/5ff348e7-56ce-4ba4-ba65-1e01c9df14a6

import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Theorems.hex_b8.hex_9b.Thm_PerishableInventory_one_level_guarantee
import Theorems.hex_1c.hex_b0.Thm_PerishableInventory_newsvendor_lower_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) :
    menuCost μ m h p w 1 ≤ ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) * optCost μ m h p w := by
  have h1 := one_level_guarantee μ hμ hint m hm h p w hh hp hw
  have hB := newsvendor_lower_bound μ hμ hint m hm h p w hh hp hw
  have he : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he0 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have he1 : Real.exp 1 - 1 ≠ 0 := by linarith
  have hρr : ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) *
      ENNReal.ofReal (1 - Real.exp (-1)) = 1 := by
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos 1).le (by linarith))]
    have h2 : Real.exp 1 * (1 - (Real.exp 1)⁻¹) = Real.exp 1 - 1 := by
      rw [mul_sub, mul_one, mul_inv_cancel₀ he0]
    rw [Real.exp_neg, div_mul_eq_mul_div, h2, div_self he1, ENNReal.ofReal_one]
  have hρ1 : 1 ≤ ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (by linarith)]
    linarith
  set C := menuCost μ m h p w 1
  set B := ENNReal.ofReal (nvCost μ h p)
  set O := optCost μ m h p w
  set r := ENNReal.ofReal (1 - Real.exp (-1))
  set ρ := ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1))
  have hCB : C - B ≤ ρ * (O - B) := by
    calc C - B = ρ * r * (C - B) := by rw [hρr, one_mul]
      _ = ρ * (r * (C - B)) := by rw [mul_assoc]
      _ ≤ ρ * (O - B) := by gcongr
  have hBB : B ≤ ρ * B := by
    calc B = 1 * B := (one_mul B).symm
      _ ≤ ρ * B := by gcongr
  calc C ≤ B + (C - B) := le_add_tsub
    _ ≤ ρ * B + ρ * (O - B) := add_le_add hBB hCB
    _ = ρ * (B + (O - B)) := by rw [mul_add]
    _ = ρ * O := by rw [add_tsub_cancel_of_le hB]
