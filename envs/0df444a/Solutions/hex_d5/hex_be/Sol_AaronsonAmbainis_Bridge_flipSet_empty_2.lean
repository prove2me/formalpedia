-- Prove2me | solution 2 for AaronsonAmbainis.Bridge.flipSet_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:46:33.546707+00:00
-- url     : https://prove2.me/submissions/de4f57e1-4e2e-4abb-8fc5-87cb7f410b6b

import Definitions.hex_a1.hex_fe.Def_AaronsonAmbainis_Statements
import Definitions.hex_45.hex_d7.Def_AaronsonAmbainis_Bridge_Basic
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset
variable {ι : Type*} [DecidableEq ι]
theorem solution (x : Cube ι) : flipSet x ∅ = x := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
