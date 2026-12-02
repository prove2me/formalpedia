-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameEvenCoeff_power_eq_partialFractions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:18:11.662352+00:00
-- url     : https://prove2.me/submissions/b177e9cf-ea25-4b5b-a0d3-45900a4e4e78

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_12.hex_83.Thm_UnitaryProducts_Corrector_hasSum_partialFraction_geometric
public import Theorems.hex_4c.hex_10.Thm_UnitaryProducts_Corrector_summable_partialFraction_power

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) :
    (∑' k : ℕ, frameEvenCoeff k * x ^ (2 * k)) =
      ∑' m : ℕ, 2 / ((2 * π * (m + 1 : ℝ)) ^ 2 - x ^ 2) := by
  let f : ℕ → ℕ → ℝ := fun k m ↦
    2 / (2 * π * (m + 1 : ℝ)) ^ (2 * k + 2) * x ^ (2 * k)
  have hrow_sum (k : ℕ) : (∑' m, f k m) = frameEvenCoeff k * x ^ (2 * k) := by
    exact tsum_mul_right
  have hprod : Summable (Function.uncurry f) := summable_partialFraction_power hx
  calc
    _ = ∑' k, ∑' m, f k m := tsum_congr fun k ↦ (hrow_sum k).symm
    _ = ∑' m, ∑' k, f k m := hprod.tsum_comm.symm
    _ = _ := tsum_congr fun m ↦ (hasSum_partialFraction_geometric (by positivity)
      (hx.trans_le (by calc
        2 * π = 2 * π * 1 := by ring
        _ ≤ 2 * π * (m + 1 : ℝ) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) m]))).tsum_eq
end UnitaryProducts.Corrector
