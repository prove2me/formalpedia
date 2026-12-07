-- Prove2me | solution 2 for PaperI.Split.n_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:34.417829+00:00
-- url     : https://prove2.me/submissions/17fa6c75-8e64-4e58-b995-43ddf5ca4af2

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
theorem solution : G.n = G.p + Fintype.card G.ι := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
