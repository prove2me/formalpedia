-- Prove2me | solution 3 for Comp.MatrixGameQ.toBimatrixQ_sum_col
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:56:09.270993+00:00
-- url     : https://prove2.me/submissions/16925a88-87b0-459d-84fd-05d8cbfe3854

import Definitions.hex_1e.hex_75.Def_Comp_Basic
import Definitions.hex_45.hex_bc.Def_Comp_MatrixGameQ
set_option autoImplicit true
open Comp
open Csg
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  [DecidableEq I] [DecidableEq J]
open Comp.MatrixGameQ
theorem solution (G : MatrixGameQ I J) (p : I → ℚ) (j : J) :
    ∑ i, p i * G.toBimatrixQ.C i j = ∑ i, p i * G.A i j := by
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
  | (try unfold G.toBimatrixQ.C; try unfold G.A; first | rfl | ring | abel | norm_num | simp_all | grind)
