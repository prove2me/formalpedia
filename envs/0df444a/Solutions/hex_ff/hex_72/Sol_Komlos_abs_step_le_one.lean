-- Prove2me | solution 1 for Komlos.abs_step_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:21:42.889731+00:00
-- url     : https://prove2.me/submissions/a560482b-3851-4f0c-ae89-d93f6e9a3d32

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
public import Theorems.hex_6d.hex_20.Thm_Komlos_abs_tent_sub_le
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (M : ℕ) (j : ℤ) : |step M j| ≤ 1 := by
  simpa [step] using abs_tent_sub_le M j (j - 1)
end Komlos
