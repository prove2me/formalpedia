-- Prove2me | solution 2 for GroundTheory.ProfCoh.charAdd_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:45:40.194147+00:00
-- url     : https://prove2.me/submissions/6fe57937-3513-44db-9719-ad8bceb74b4b

import Mathlib
import Definitions.hex_07.hex_7f.Def_GroundTheory_ProfiniteCohomology_CyclicCupGaloisDefs
import Definitions.hex_8a.hex_f9.Def_GroundTheory_ProfiniteCohomology_CyclicCupInflation
import Definitions.hex_ca.hex_ec.Def_GroundTheory_ProfiniteCohomology_CupProducts_ExistsCocycleMapFEqD
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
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
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
omit [IsTopologicalGroup G]
theorem solution (χ : Additive G →ₜ+ QZ) (x : Additive G) :
    charAdd χ x = QZ.toAddCircle (χ x) := by 
  rfl
