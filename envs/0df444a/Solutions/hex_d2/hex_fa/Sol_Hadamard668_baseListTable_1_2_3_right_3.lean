-- Prove2me | solution 3 for Hadamard668.baseListTable_1_2_3_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:03:58.375475+00:00
-- url     : https://prove2.me/submissions/b170f350-888b-4079-bb9e-c8f8a6fbaa6c

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    baseListTable 1 2 3 true = baseExpectedTable 1 2 3 true := by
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
  | (try unfold baseListTable; try unfold true; try unfold baseExpectedTable; first | rfl | ring | abel | norm_num | simp_all | grind)
