-- Prove2me | solution 2 for AaronsonAmbainis.card_cube
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:21.137624+00:00
-- url     : https://prove2.me/submissions/5d1b1a48-e77b-42bf-b967-c694a3522399

import Definitions.hex_d6.hex_7c.Def_AaronsonAmbainis_AllPairsDefs
import Definitions.hex_e7.hex_86.Def_AaronsonAmbainis_TwoSided_Basic
set_option autoImplicit true
open AaronsonAmbainis
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem solution : Fintype.card (Cube ι) = 2 ^ Fintype.card ι := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
