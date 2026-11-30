-- Prove2me | solution 1 for Komlos.sum_Icc_comp_tent_add_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:23:49.477779+00:00
-- url     : https://prove2.me/submissions/fe3e80a5-e971-48e0-962b-4a6dd048621e

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Theorems.hex_55.hex_33.Thm_Komlos_tent_eq_zero
public import Theorems.hex_34.hex_4d.Thm_Komlos_tent_add_one
public import Theorems.hex_d4.hex_4e.Thm_Komlos_Icc_neg_add_one

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (M : ℕ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ j ∈ Icc (-(M + 1 : ℤ)) (M + 1), f (tent (M + 1) j)
      = ∑ j ∈ Icc (-(M : ℤ)) M, f (tent M j + 1) := by
  rw [Icc_neg_add_one, sum_insert (by grind),
    sum_insert (by grind), tent_eq_zero (le_abs'.2 (by grind)),
    tent_eq_zero (le_abs'.2 (by grind)), hf, zero_add, zero_add]
  apply sum_congr rfl
  intro j hj
  rw [tent_add_one (abs_le.2 (mem_Icc.1 hj))]
end Komlos
