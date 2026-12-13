-- Prove2me | solution 2 for SquareMaximality.Dual.squareGridCoord_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:03.951538+00:00
-- url     : https://prove2.me/submissions/82c13f3a-a86d-49a1-a50e-6112545743f0

import Mathlib
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
theorem solution (n : ℕ) (p : Fin n × Fin n) :
    squareGridCoord n p = (p.1.1, p.2.1) := by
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
  | (try unfold squareGridCoord; first | rfl | simp_all | ring | omega | grind | aesop)
