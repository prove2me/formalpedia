-- Prove2me | solution 2 for AaronsonAmbainis.flipSet_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:46:33.845025+00:00
-- url     : https://prove2.me/submissions/05be1b3c-a75b-4aeb-ad0b-572553b5fbdc

import Definitions.hex_d6.hex_7c.Def_AaronsonAmbainis_AllPairsDefs
import Definitions.hex_e7.hex_86.Def_AaronsonAmbainis_TwoSided_Basic
set_option autoImplicit true
open AaronsonAmbainis
open Finset
variable {ι : Type*} [DecidableEq ι]
theorem solution (x : Cube ι) : flipSet x ∅ = x := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
