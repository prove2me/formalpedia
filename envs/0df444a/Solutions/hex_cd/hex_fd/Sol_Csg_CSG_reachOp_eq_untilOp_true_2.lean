-- Prove2me | solution 2 for Csg.CSG.reachOp_eq_untilOp_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:23:17.690998+00:00
-- url     : https://prove2.me/submissions/94c3a884-4819-44fb-b2d7-931d30f6227a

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
