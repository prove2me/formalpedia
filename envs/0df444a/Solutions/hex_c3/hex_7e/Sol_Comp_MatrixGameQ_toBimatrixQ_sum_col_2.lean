-- Prove2me | solution 2 for Comp.MatrixGameQ.toBimatrixQ_sum_col
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:42:51.646385+00:00
-- url     : https://prove2.me/submissions/c6de93ab-607d-4f74-8028-b2ac9766ca36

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
