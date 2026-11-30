-- Prove2me | solution 1 for Komlos.tent_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:41:13.218797+00:00
-- url     : https://prove2.me/submissions/4b0fad80-62f5-48ba-a83d-61ca3a7cbde6

module
public import Mathlib
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (M : ℕ) (j : ℤ) : 0 ≤ tent M j := le_max_right _ _
end Komlos
