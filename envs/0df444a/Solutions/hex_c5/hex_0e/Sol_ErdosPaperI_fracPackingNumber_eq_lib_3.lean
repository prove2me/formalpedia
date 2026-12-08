-- Prove2me | solution 3 for ErdosPaperI.fracPackingNumber_eq_lib
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:43.321214+00:00
-- url     : https://prove2.me/submissions/cd4e5849-dade-43f1-9208-467ef5a4db12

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
  | (try unfold fracPackingNumber; try unfold PaperI.fracPackingNumber; first | rfl | ring | abel | norm_num | simp_all | grind)
