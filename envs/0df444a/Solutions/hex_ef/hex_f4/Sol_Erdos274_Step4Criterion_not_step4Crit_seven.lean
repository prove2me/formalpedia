-- Prove2me | solution 1 for Erdos274.Step4Criterion.not_step4Crit_seven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:11.384771+00:00
-- url     : https://prove2.me/submissions/3446404e-8e31-4148-977d-2841a89641e0

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Theorems.hex_63.hex_ed.Thm_Erdos274_PrimeOrder_piBelow_seven
public import Theorems.hex_b0.hex_5a.Thm_Erdos274_PrimeOrder_sOrd_seven


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder
namespace Erdos274.Step4Criterion
theorem _root_.solution : ¬ step4Crit 7 := by
  rw [step4Crit, piBelow_seven, sOrd_seven]
  norm_num
end Erdos274.Step4Criterion
