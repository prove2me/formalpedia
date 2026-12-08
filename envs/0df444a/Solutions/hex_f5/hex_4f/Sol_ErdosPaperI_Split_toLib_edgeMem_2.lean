-- Prove2me | solution 2 for ErdosPaperI.Split.toLib_edgeMem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:22.092176+00:00
-- url     : https://prove2.me/submissions/4a60ea59-5c9e-45f4-997d-78d240a0cf32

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
theorem solution (G : Split) (e : G.Edge) (T : G.Triangle) :
    G.toLib.edgeMem e T ↔ G.edgeMem e T := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold G.toLib.edgeMem; try unfold G.edgeMem; first | tauto | simp_all | grind | aesop)
