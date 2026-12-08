-- Prove2me | solution 3 for HodgeChi.cubica_es_Fano
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:08.247434+00:00
-- url     : https://prove2.me/submissions/1763c4b7-2393-427b-bde3-a6d7499601fe

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi
theorem solution : pg 2 2 = 0 := by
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
