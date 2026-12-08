-- Prove2me | solution 3 for Csg.CSG.reachOp_eq_untilOp_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:09:02.730327+00:00
-- url     : https://prove2.me/submissions/3105f6fe-bcbf-4757-beff-a629e505d6c3

import Definitions.hex_d5.hex_d6.Def_Csg_CsgMonotone
import Definitions.hex_5d.hex_68.Def_Csg_ReachOp
import Definitions.hex_85.hex_f2.Def_Csg_UntilOp
set_option autoImplicit true
open Csg
open Csg.CSG
variable {S A1 A2 : Type*} [Fintype S] [Fintype A1] [Fintype A2] [Nonempty A1] [Nonempty A2]
  [DecidableEq A1] [DecidableEq A2]
variable (C : CSG S A1 A2)
theorem solution (goal : S → Prop) [DecidablePred goal]
    (hr : ∀ s a1 a2, C.r s a1 a2 = 0) :
    C.reachOp goal hr = C.untilOp (fun _ => True) goal hr := by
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
  | (try unfold C.reachOp; try unfold goal; try unfold C.untilOp; first | rfl | ring | abel | norm_num | simp_all | grind)
