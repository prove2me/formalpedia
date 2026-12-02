-- Prove2me | solution 1 for UnitaryProducts.Corrector.centerCoeff_power_eq_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:24:11.477655+00:00
-- url     : https://prove2.me/submissions/ae7c396d-7946-4419-bcab-e81043d20a3d

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_f5.hex_b3.Thm_UnitaryProducts_Corrector_summable_frameCoeff_power

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) :
    (∑' n : ℕ, centerCoeff n * x ^ n) =
      (∑' n : ℕ, frameCoeff n * x ^ n) - (∑' n : ℕ, frameCoeff n * (x / 2) ^ n) / 2 := by
  have hh : |x / 2| < 2 * π := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [pi_pos]
  rw [← tsum_div_const, ← (summable_frameCoeff_power hx).tsum_sub
    ((summable_frameCoeff_power hh).div_const 2)]
  apply tsum_congr
  intro n
  simp only [centerCoeff, pow_succ, div_pow]
  ring
end UnitaryProducts.Corrector
