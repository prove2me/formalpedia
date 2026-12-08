-- Prove2me | solution 3 for Light.toNat_natCast_add_natCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:18:55.392572+00:00
-- url     : https://prove2.me/submissions/7c96c293-f0f3-4491-ba0c-5e13ac75d153

module
public import Definitions.hex_4d.hex_f8.Def_Submission_ThreeSumApsp_Lang_Syntax
public import Definitions.hex_f8.hex_c5.Def_Submission_ThreeSumApsp_Util_Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Ring
public import Definitions.hex_d2.hex_9b.Def_Submission_ThreeSumApsp_Lang_Logic
set_option autoImplicit false
public section
open Light
variable {lim : Limits} {P : Program} {d : ℕ}
attribute [simp] Expr.val Expr.cost Expr.Safe Op.eval Cond.Holds Cond.cost Cond.Safe frame
theorem solution (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold toNat; first | rfl | omega | ring | norm_num | simp_all | grind)
