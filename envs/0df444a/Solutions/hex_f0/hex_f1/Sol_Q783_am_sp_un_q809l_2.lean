-- Prove2me | solution 2 for Q783.am_sp_un_q809l
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:19:38.523568+00:00
-- url     : https://prove2.me/submissions/54307950-79d4-4eb2-85fd-1fa9a4cb5a5e

import Mathlib
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000
open Q783
open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772
variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}
variable {e : State} {R : RegFile} {V : VRegFile} {M : Memory} {pc : BitVec 64} {ps : PState}
theorem solution (off : BitVec 64) :
    evalAddrMode (st e R V M pc ps) (.UnscaledOffset .sp off) = (e.sp + off, none) := by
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
  | (try unfold evalAddrMode; try unfold UnscaledOffset; try unfold off; first | rfl | ring | abel | norm_num | simp_all | grind)
