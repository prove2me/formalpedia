-- Prove2me | solution 2 for ULHC.T.time_bind
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:48.919565+00:00
-- url     : https://prove2.me/submissions/df6e8dbe-56aa-4cce-8229-2d14a1d352e4

import Mathlib
import Definitions.hex_4d.hex_33.Def_ULHC_Algorithm
import Definitions.hex_07.hex_99.Def_ULHC_Timed_TimeM
set_option autoImplicit true
open ULHC ULHC.T
open Finset
variable {α β : Type}
theorem solution (m : TimeM α) (f : α → TimeM β) :
    (m >>= f).time = m.time + (f m.ret).time := by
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
  | (try unfold time; try unfold m.time; try unfold m.ret; first | rfl | ring | abel | norm_num | simp_all | grind)
