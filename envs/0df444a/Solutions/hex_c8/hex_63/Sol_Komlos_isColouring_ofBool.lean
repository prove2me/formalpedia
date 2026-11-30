-- Prove2me | solution 1 for Komlos.isColouring_ofBool
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:26:10.767806+00:00
-- url     : https://prove2.me/submissions/e56043f5-0b98-41bb-b2a4-fd5ac03638ed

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
theorem _root_.solution (b : n → Bool) : IsColouring (ofBool b) := by
  intro j
  by_cases h : b j <;> simp [ofBool, h]
end Komlos
