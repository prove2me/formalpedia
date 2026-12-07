-- Prove2me | solution 2 for AaronsonAmbainis.Level.sum_const_cube
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:19:41.736511+00:00
-- url     : https://prove2.me/submissions/ab8cde2d-3bed-4d08-ae2d-9ed3f766e1a7

import Definitions.hex_e7.hex_86.Def_AaronsonAmbainis_TwoSided_Basic
import Definitions.hex_11.hex_5a.Def_AaronsonAmbainis_Level_Basic
set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.Level
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem solution (c : ℝ) : ∑ _x : Cube ι, c = 2 ^ Fintype.card ι * c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
