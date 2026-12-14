-- Prove2me | solution 2 for ULHC.T.flipT_ret
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:15.195478+00:00
-- url     : https://prove2.me/submissions/607b6443-d8ab-48cd-8189-906dfaaf7c1d

import Mathlib
import Definitions.hex_d9.hex_77.Def_ULHC_Timed_Conn
import Definitions.hex_6c.hex_ce.Def_ULHC_CostStrips
import Definitions.hex_d8.hex_b3.Def_ULHC_Timed_Strips
import Theorems.hex_c8.hex_ea.Thm_ULHC_APair_flip

set_option autoImplicit true
open ULHC ULHC.T
open Finset
theorem solution (G : Finset Edge) (u : Pt) : (flipT G u).ret = flip G u := by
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
  | (try unfold flipT; try unfold ret; try unfold flip; first | rfl | ring | abel | norm_num | simp_all | grind)
