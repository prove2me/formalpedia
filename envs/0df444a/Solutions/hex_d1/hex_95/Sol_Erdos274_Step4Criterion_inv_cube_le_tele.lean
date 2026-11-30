-- Prove2me | solution 1 for Erdos274.Step4Criterion.inv_cube_le_tele
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:07.797207+00:00
-- url     : https://prove2.me/submissions/7b9cf662-e3a1-4fba-8dca-ceb7a0b003ab

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder
namespace Erdos274.Step4Criterion
theorem _root_.solution (a : ℚ) (ha : 1 ≤ a) :
    ((a + 1) ^ 3)⁻¹ ≤ 1 / (2 * a ^ 2) - 1 / (2 * (a + 1) ^ 2) := by
  have h0 : 0 < a := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (a + 1)) (by linarith : (0 : ℚ) ≤ 6 * a + 2)]
end Erdos274.Step4Criterion
