-- Prove2me | solution 2 for GroundTheory.ProfCoh.dualMap_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:45:40.016406+00:00
-- url     : https://prove2.me/submissions/acedaaee-052f-4732-9d76-002bf6da63fe

import Mathlib
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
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
variable {k G : Type u} [CommRing k] [Group G]
theorem solution (D A : Rep.{u} k G) : dualMap D (𝟙 A) = 𝟙 (dualRep D A) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
