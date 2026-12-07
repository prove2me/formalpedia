-- Prove2me | solution 2 for GroundTheory.ProfCoh.Supernatural.le_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:32.773162+00:00
-- url     : https://prove2.me/submissions/37a965df-8942-4044-b26e-98619554fbad

import Mathlib
import Definitions.hex_9f.hex_8c.Def_GroundTheory_ProfiniteCohomology_Supernatural
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open GroundTheory.ProfCoh.Supernatural
theorem solution {a b : Supernatural} : a ≤ b ↔ ∀ p, a.exp p ≤ b.exp p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
