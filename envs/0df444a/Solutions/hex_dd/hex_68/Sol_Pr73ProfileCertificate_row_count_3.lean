-- Prove2me | solution 3 for Pr73ProfileCertificate.row_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:50.966659+00:00
-- url     : https://prove2.me/submissions/c4d2a1df-d0d4-467f-8d9c-d225e59eba0e

import Definitions.hex_d5.hex_fc.Def_AnalyticEnclosures
import Definitions.hex_15.hex_8f.Def_Pr73ProfileCertificate
set_option autoImplicit true
open Pr73ProfileCertificate
open AnalyticEnclosures
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution : rows.length = 26 := by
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
  | (try unfold rows.length; first | rfl | ring | abel | norm_num | simp_all | grind)
