-- Prove2me | solution 2 for Scott1980.Neighborhood.Lindenbaum.toSet_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:27.551613+00:00
-- url     : https://prove2.me/submissions/0776b4f1-f90e-418f-a6dc-920d2dfde515

import Mathlib
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
theorem solution (φ : Formula) :
    Lindenbaum.toSet ⟦φ⟧ = evalSet φ := by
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
  | (try unfold Lindenbaum.toSet; try unfold evalSet; first | rfl | ring | abel | norm_num | simp_all | grind)
