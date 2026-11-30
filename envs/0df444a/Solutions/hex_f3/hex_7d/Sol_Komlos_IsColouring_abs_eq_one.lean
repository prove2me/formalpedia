-- Prove2me | solution 1 for Komlos.IsColouring.abs_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:26:15.691932+00:00
-- url     : https://prove2.me/submissions/60c1d986-7690-4c08-ab5a-a08f67ee85d2

module
public import Mathlib
public import Definitions.hex_fe.hex_4c.Def_Komlos_Discrepancy

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix
variable {m n : Type*}
namespace Komlos
namespace IsColouring
theorem _root_.solution {χ : n → ℝ} (hχ : IsColouring χ) (j : n) : |χ j| = 1 := by
  rcases hχ j with h | h <;> simp [h]
end IsColouring
end Komlos
