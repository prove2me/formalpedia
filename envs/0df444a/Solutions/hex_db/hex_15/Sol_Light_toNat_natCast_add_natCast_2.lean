-- Prove2me | solution 2 for Light.toNat_natCast_add_natCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:50.768688+00:00
-- url     : https://prove2.me/submissions/f5d42c23-99d7-4c6f-8c30-0da65de8d5e3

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
