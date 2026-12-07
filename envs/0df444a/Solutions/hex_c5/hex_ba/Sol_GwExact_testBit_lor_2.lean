-- Prove2me | solution 2 for GwExact.testBit_lor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:32:56.886501+00:00
-- url     : https://prove2.me/submissions/4545d9f2-bbe0-44d7-9657-24813550ba9e

module
public import Definitions.hex_56.hex_48.Def_GwExact_Check
set_option autoImplicit true
@[expose] public section
public section
open GwExact
theorem solution (a b v : Nat) : (Nat.lor a b).testBit v = (a.testBit v || b.testBit v) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
