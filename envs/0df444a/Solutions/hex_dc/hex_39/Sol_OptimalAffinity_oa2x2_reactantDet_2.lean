-- Prove2me | solution 2 for OptimalAffinity.oa2x2_reactantDet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:22.40753+00:00
-- url     : https://prove2.me/submissions/8d2ddc97-337f-486a-89db-879106b9b961

module
public import Definitions.hex_1a.hex_5e.Def_proofs_OptimalAffinity_Affinity
public import Definitions.hex_72.hex_d3.Def_proofs_OptimalAffinity_SourceBridge
set_option autoImplicit true
@[expose] public section
public section
open OptimalAffinity
noncomputable section
theorem solution : reactantDet oa2x2 = 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
