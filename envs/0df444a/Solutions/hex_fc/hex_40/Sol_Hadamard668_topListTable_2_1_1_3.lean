-- Prove2me | solution 3 for Hadamard668.topListTable_2_1_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:22.872481+00:00
-- url     : https://prove2.me/submissions/97f03449-c153-46b8-8b2c-56b9ea3a652a

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    topListTable 2 1 1 = topExpectedTable 2 1 1 := by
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
  | (try unfold topListTable; try unfold topExpectedTable; first | rfl | ring | abel | norm_num | simp_all | grind)
