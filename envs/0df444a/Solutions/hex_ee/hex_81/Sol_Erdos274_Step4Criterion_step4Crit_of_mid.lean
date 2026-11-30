-- Prove2me | solution 1 for Erdos274.Step4Criterion.step4Crit_of_mid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:05.896774+00:00
-- url     : https://prove2.me/submissions/1aaa39ed-7795-4b00-91f3-6ab7f63f4a7c

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Theorems.hex_98.hex_68.Thm_Erdos274_Step4Criterion_step4Crit_of_range3
public import Theorems.hex_05.hex_26.Thm_Erdos274_PrimeOrder_piBelow_def
public import Theorems.hex_d1.hex_0b.Thm_Erdos274_PrimeOrder_rangeBound3_def
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty


section
@[expose] public section
namespace Erdos274
namespace Step4Criterion
open Finset PrimeOrder
private theorem primesBelow_251 :
    Nat.primesBelow 251 =
      {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
        73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
        157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
        239, 241} := by decide +kernel
end Step4Criterion
end Erdos274
end
end

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder
namespace Erdos274.Step4Criterion
theorem _root_.solution {p : ℕ} (hp : p.Prime) (h37 : 37 ≤ p) (h255 : p ≤ 255) :
    step4Crit p := by
  rcases le_or_gt p 251 with h | h
  · refine step4Crit_of_range3 hp (by norm_num) h37 h ?_
    simp only [piBelow_def, rangeBound3_def, primesBelow_251, mertensProd]
    norm_num [min_def]
  · interval_cases p <;> norm_num at hp
end Erdos274.Step4Criterion
