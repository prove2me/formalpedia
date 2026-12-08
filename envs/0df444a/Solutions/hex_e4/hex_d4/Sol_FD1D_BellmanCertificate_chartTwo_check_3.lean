-- Prove2me | solution 3 for FD1D.BellmanCertificate.chartTwo_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:30:23.131433+00:00
-- url     : https://prove2.me/submissions/69020d20-076d-4ec9-aa4d-735c6ce62b41

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution : allNonnegative3 chartTwo = true := by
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
  | (try unfold allNonnegative3; try unfold chartTwo; try unfold true; first | rfl | ring | abel | norm_num | simp_all | grind)
