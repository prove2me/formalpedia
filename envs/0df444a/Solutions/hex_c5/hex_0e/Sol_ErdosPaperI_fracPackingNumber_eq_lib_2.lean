-- Prove2me | solution 2 for ErdosPaperI.fracPackingNumber_eq_lib
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:23:06.770852+00:00
-- url     : https://prove2.me/submissions/04a94861-a186-46a3-a0e0-23fd8080cfd7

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
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : fracPackingNumber G = PaperI.fracPackingNumber G := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
