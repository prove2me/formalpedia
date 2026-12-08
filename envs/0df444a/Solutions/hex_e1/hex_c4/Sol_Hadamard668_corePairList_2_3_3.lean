-- Prove2me | solution 3 for Hadamard668.corePairList_2_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:30:17.970495+00:00
-- url     : https://prove2.me/submissions/4f7659f2-4947-4f2d-ac9b-90d7e4a8539d

import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution : corePairCheckList 2 3 = true := by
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
  | (try unfold corePairCheckList; try unfold true; first | rfl | ring | abel | norm_num | simp_all | grind)
