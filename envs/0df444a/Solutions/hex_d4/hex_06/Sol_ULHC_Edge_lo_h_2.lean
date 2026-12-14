-- Prove2me | solution 2 for ULHC.Edge.lo_h
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:17:48.516825+00:00
-- url     : https://prove2.me/submissions/46263b9d-159c-4002-9910-1e707b85a7b8

import Mathlib
import Definitions.hex_d0.hex_0c.Def_ULHC_Grid
set_option autoImplicit true
open ULHC
theorem solution (p : Pt) : (Edge.mk .h p).lo = (p.1, p.2 - 1) := by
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
  | (try unfold Edge.mk; first | rfl | ring | abel | norm_num | simp_all | grind)
