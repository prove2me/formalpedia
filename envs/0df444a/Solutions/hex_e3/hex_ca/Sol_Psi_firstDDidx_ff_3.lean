-- Prove2me | solution 3 for Psi.firstDDidx_ff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:01:25.506433+00:00
-- url     : https://prove2.me/submissions/9adc2848-c170-4b27-9ad1-ff58cc8478d5

import Definitions.hex_4b.hex_13.Def_RequestProject_Psi_RiseComp
import Definitions.hex_fd.hex_f5.Def_RequestProject_Psi_Forward
set_option autoImplicit true
open Psi
theorem solution (r : List Bool) : firstDDidx (false :: false :: r) = some 0 := by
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
  | (try unfold some; first | rfl | ring | abel | norm_num | simp_all | grind)
