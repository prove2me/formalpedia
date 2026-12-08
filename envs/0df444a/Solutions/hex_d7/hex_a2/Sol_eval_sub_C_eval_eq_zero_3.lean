-- Prove2me | solution 3 for eval_sub_C_eval_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:45:37.081138+00:00
-- url     : https://prove2.me/submissions/980c9fab-bcf0-402f-981a-24205c3f5d99

import Definitions.hex_68.hex_f2.Def_Operator_Crouzeix_ScalarCompanionBoundary
import Mathlib.Algebra.Polynomial.FieldDivision
import Definitions.hex_1f.hex_29.Def_Operator_Crouzeix_ScalarCompanionPlemelj
set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Interval Real
theorem solution (p : Polynomial ℂ) (xi : ℂ) :
    Polynomial.eval xi (p - Polynomial.C (Polynomial.eval xi p)) = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Polynomial.eval; try unfold Polynomial.C; first | rfl | simp_all | ring | omega | grind | aesop)
