-- Prove2me | solution 3 for Psi.firstDDidx_ft
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:29:40.938488+00:00
-- url     : https://prove2.me/submissions/813b52bf-9bf5-4f93-add7-4dd4dcd9a720

import Definitions.hex_4b.hex_13.Def_RequestProject_Psi_RiseComp
import Definitions.hex_fd.hex_f5.Def_RequestProject_Psi_Forward
set_option autoImplicit true
open Psi
theorem solution (r : List Bool) :
    firstDDidx (false :: true :: r) = (firstDDidx (true :: r)).map (· + 1) := by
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
  | (try unfold map; first | rfl | ring | abel | norm_num | simp_all | grind)
