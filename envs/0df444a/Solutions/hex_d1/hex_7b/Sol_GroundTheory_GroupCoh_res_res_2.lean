-- Prove2me | solution 2 for GroundTheory.GroupCoh.res_res
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:19:26.655479+00:00
-- url     : https://prove2.me/submissions/c853de5e-84e5-4a80-98e3-44511d53c355

import Mathlib
import Definitions.hex_7c.hex_c6.Def_GroundTheory_TateCohomology_CohTrivialBasic
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_9c.hex_9b.Def_GroundTheory_TateCohomology_TateGroupIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits Rep
universe u
variable {k G : Type u} [CommRing k] [Group G]
omit [Group G]
theorem solution {H K : Type u} [Group H] [Group K] [Group G] (f : H →* K) (g : K →* G)
    (A : Rep.{u} k G) : res f (res g A) = res (g.comp f) A := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
