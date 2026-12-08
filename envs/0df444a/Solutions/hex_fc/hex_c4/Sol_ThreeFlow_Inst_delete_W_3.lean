-- Prove2me | solution 3 for ThreeFlow.Inst.delete_W
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:10.683067+00:00
-- url     : https://prove2.me/submissions/74145631-c2fa-40ae-8f0e-d7b46602ae5a

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
theorem solution (I : Inst V E) (e : E) (s : ZMod 3) : (I.delete e s).W = I.W := by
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
  | (try unfold I.delete; try unfold I.W; first | rfl | ring | abel | norm_num | simp_all | grind)
