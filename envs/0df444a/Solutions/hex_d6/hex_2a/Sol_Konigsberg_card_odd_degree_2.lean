-- Prove2me | solution 2 for Konigsberg.card_odd_degree
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:38.678208+00:00
-- url     : https://prove2.me/submissions/85dfac22-d338-4ce0-9e64-405afdf2a6cf

module
public import Definitions.hex_0f.hex_80.Def_Euler_Basic
public import Mathlib.Tactic.FinCases
public import Definitions.hex_54.hex_d8.Def_Euler_Konigsberg
set_option autoImplicit true
@[expose] public section
public section
open Konigsberg
theorem solution : Fintype.card {v : Fin 11 | Odd (graph.degree v)} = 4 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
