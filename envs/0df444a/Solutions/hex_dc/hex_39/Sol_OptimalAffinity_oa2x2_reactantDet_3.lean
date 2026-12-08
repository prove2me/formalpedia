-- Prove2me | solution 3 for OptimalAffinity.oa2x2_reactantDet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:57.102664+00:00
-- url     : https://prove2.me/submissions/07b82236-53a5-4647-85f3-d16632946c9a

module
public import Definitions.hex_1a.hex_5e.Def_proofs_OptimalAffinity_Affinity
public import Definitions.hex_72.hex_d3.Def_proofs_OptimalAffinity_SourceBridge
set_option autoImplicit true
@[expose] public section
public section
open OptimalAffinity
noncomputable section
theorem solution : reactantDet oa2x2 = 2 := by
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
  | (try unfold reactantDet; try unfold oa2x2; first | rfl | ring | abel | norm_num | simp_all | grind)
