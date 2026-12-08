-- Prove2me | solution 3 for ErdosPaperI.Split.toLib_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:32:27.836971+00:00
-- url     : https://prove2.me/submissions/7267d487-774f-492b-8bb1-b3b2cbf50916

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold G.toLib.n; try unfold G.n; first | rfl | ring | abel | norm_num | simp_all | grind)
