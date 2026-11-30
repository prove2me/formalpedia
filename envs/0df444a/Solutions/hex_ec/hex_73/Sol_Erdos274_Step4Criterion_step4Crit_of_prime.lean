-- Prove2me | solution 1 for Erdos274.Step4Criterion.step4Crit_of_prime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:27.514903+00:00
-- url     : https://prove2.me/submissions/b94dce38-4807-439f-b7e3-2a2b3e4d3489

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Theorems.hex_a8.hex_44.Thm_Erdos274_Step4Criterion_step4Crit_of_le_thirtyone
public import Theorems.hex_ee.hex_81.Thm_Erdos274_Step4Criterion_step4Crit_of_mid
public import Theorems.hex_a4.hex_09.Thm_Erdos274_Step4Criterion_step4Crit_of_ge

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder
namespace Erdos274.Step4Criterion
theorem _root_.solution {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h7 : p ≠ 7) :
    step4Crit p := by
  rcases le_or_gt p 31 with h | h
  · exact step4Crit_of_le_thirtyone hp h5 h h7
  rcases lt_or_ge p 256 with h' | h'
  · refine step4Crit_of_mid hp ?_ (by omega)
    rcases Nat.lt_or_ge p 37 with hlt | hge
    · interval_cases p <;> norm_num at hp
    · exact hge
  · exact step4Crit_of_ge hp h'
end Erdos274.Step4Criterion
