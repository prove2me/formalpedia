-- Prove2me | solution 1 for Erdos274.Step4Criterion.step4Crit_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:12:37.029176+00:00
-- url     : https://prove2.me/submissions/c62252b2-363a-49ad-8ad9-d857e33d59e2

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Theorems.hex_89.hex_9b.Thm_Erdos274_PrimeOrder_piBelow_nonneg
public import Theorems.hex_d9.hex_00.Thm_Erdos274_PrimeOrder_sOrd_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder
namespace Erdos274.Step4Criterion
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) {C S : ℚ} (hC : piBelow p ≤ C)
    (hS : sOrd p ≤ S) (h : C * (S + 1 / ((p : ℚ) - 1)) < 1) : step4Crit p := by
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  have h0 : 0 ≤ sOrd p + 1 / ((p : ℚ) - 1) := by
    have := sOrd_nonneg p
    positivity
  refine lt_of_le_of_lt ?_ h
  exact mul_le_mul hC (by linarith) h0 ((piBelow_nonneg p).trans hC)
end Erdos274.Step4Criterion
