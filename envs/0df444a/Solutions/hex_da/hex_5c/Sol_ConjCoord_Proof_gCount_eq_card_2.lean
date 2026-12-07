-- Prove2me | solution 2 for ConjCoord.Proof.gCount_eq_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:18.17582+00:00
-- url     : https://prove2.me/submissions/fe9343c0-7553-4861-98f5-44e0d00f3a0b

module
public import Definitions.hex_c7.hex_42.Def_ConjCoord_Reps
public import Definitions.hex_fa.hex_1c.Def_ConjCoord_TwoSquares
set_option autoImplicit true
@[expose] public section
public section
open Finset
open ConjCoord ConjCoord.Proof
theorem solution (m : ℕ) : gCount m = (gset m).card := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
