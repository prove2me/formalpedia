-- Prove2me | solution 2 for GlobalTheory.OrbitAvg.mem_stab
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:37.53848+00:00
-- url     : https://prove2.me/submissions/f205ec3e-08cb-4bc2-87a8-d1cc75d7e0ba

import Mathlib
import Definitions.hex_16.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAveragingProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.OrbitAvg
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (π : G →* Module.End ℂ V) (L : Subgroup G)
theorem solution {x : V} {l : L} : l ∈ stab π L x ↔ π (l : G) x = x := by 
  exact Iff.rfl
