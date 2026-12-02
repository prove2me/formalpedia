-- Prove2me | solution 1 for UnitaryProducts.Corrector.summable_frameEvenCoeff_power
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:08:46.071176+00:00
-- url     : https://prove2.me/submissions/4c113fe8-cdbb-4c3e-a8b3-8a76593870f3

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_1e.hex_a5.Thm_UnitaryProducts_Corrector_frameEvenCoeff_le

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) :
    Summable (fun k : ℕ ↦ frameEvenCoeff k * x ^ (2 * k)) := by
  have hr : |x / (2 * π)| < 1 := by
    rw [abs_div, abs_of_pos Real.two_pi_pos]
    exact (div_lt_one Real.two_pi_pos).mpr hx
  have hr2 : (x / (2 * π)) ^ 2 < 1 := by
    simpa only [one_pow, sq_abs] using
      pow_lt_pow_left₀ hr (abs_nonneg (x / (2 * π))) (by decide : 2 ≠ 0)
  have hsum := (summable_geometric_of_lt_one (sq_nonneg (x / (2 * π))) hr2).mul_left
    (frameEvenCoeff 0)
  apply Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (tsum_nonneg fun m ↦ by positivity) (Even.pow_nonneg (even_two_mul k) x))
    (fun k ↦ ?_) hsum
  calc
    _ ≤ (frameEvenCoeff 0 / (2 * π) ^ (2 * k)) * x ^ (2 * k) :=
      mul_le_mul_of_nonneg_right (frameEvenCoeff_le k) (Even.pow_nonneg (even_two_mul k) x)
    _ = frameEvenCoeff 0 * ((x / (2 * π)) ^ 2) ^ k := by
      rw [← pow_mul, div_pow]
      ring
end UnitaryProducts.Corrector
