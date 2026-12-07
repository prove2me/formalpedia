-- Prove2me | solution 2 for GroundTheory.ProfCoh.smulSubrepProj_smulSubrepIncl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:28:56.340559+00:00
-- url     : https://prove2.me/submissions/c5d7ca93-595d-4372-8b04-c38e3060ce10

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b6.hex_48.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Primary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] (M : Rep.{u} k G) (c : k)
theorem solution : smulSubrepProj M c ≫ smulSubrepIncl M c = c • 𝟙 M := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
