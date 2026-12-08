-- Prove2me | solution 3 for ThreeFlow.Inst.flip_measure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:38.225356+00:00
-- url     : https://prove2.me/submissions/f7b544d8-82ff-437f-875a-e03b20c0f915

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
theorem solution (e : E) : (I.flip e).measure = I.measure := by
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
  | (try unfold I.flip; try unfold measure; try unfold I.measure; first | rfl | ring | abel | norm_num | simp_all | grind)
