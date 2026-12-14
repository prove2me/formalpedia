-- Prove2me | solution 2 for Kissing4Box_root_xL_yR_zR_xL.group09_fact4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:47.737622+00:00
-- url     : https://prove2.me/submissions/287028b8-b6c6-4c5c-bdaa-fa5d61f5dcc8

import Mathlib
import Definitions.hex_1d.hex_cb.Def_Kissing4_root_xL_yR_zR_xL
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xL FourDimBranch_root_xL_yR_zR_xL.Checkpoint FourDimBranch_root_xL_yR_zR_xL.CheckCore
theorem solution :
  ((bisectPair rootGramDegree gram_root1s1s1s1s1s1s1s1s1 .y).2 = gram_root1s1s1s1s1s1s1s1s1s1) := by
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
  | (try unfold bisectPair; try unfold rootGramDegree; try unfold gram_root1s1s1s1s1s1s1s1s1; first | rfl | ring | abel | norm_num | simp_all | grind)
