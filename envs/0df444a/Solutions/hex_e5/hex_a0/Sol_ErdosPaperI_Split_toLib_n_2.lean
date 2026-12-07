-- Prove2me | solution 2 for ErdosPaperI.Split.toLib_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:28.711774+00:00
-- url     : https://prove2.me/submissions/dc5c8e3e-5aab-48a7-a5aa-9e2bc2da6d7b

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
set_option autoImplicit true
@[expose] public section
public section
open ErdosPaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
theorem solution (G : Split) : G.toLib.n = G.n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
