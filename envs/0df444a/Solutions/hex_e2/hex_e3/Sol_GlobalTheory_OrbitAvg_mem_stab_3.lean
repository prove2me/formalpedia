-- Prove2me | solution 3 for GlobalTheory.OrbitAvg.mem_stab
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T07:10:22.205957+00:00
-- url     : https://prove2.me/submissions/e3f07a3a-eee6-4efc-91a2-e02e4a61e778

import Mathlib
import Definitions.hex_16.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAveragingProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.OrbitAvg
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (π : G →* Module.End ℂ V) (L : Subgroup G)
theorem solution {x : V} {l : L} : l ∈ stab π L x ↔ π (l : G) x = x := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
