-- Prove2me | solution 2 for NRR.SignedInterval.coord_center
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:24.303471+00:00
-- url     : https://prove2.me/submissions/a4c78d46-64cb-45a5-b1b5-9fc5f64bdfc4

import Mathlib
import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval
theorem solution : coord center = 0 := by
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
  | (try unfold coord; try unfold center; first | rfl | ring | abel | norm_num | simp_all | grind)
