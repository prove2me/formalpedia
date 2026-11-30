-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyFunctor_obj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T04:49:44.36461+00:00
-- url     : https://prove2.me/submissions/a97f13f6-fe1a-4bfc-9219-3d8ae8474f19

import Mathlib
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality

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
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (k G)
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (A : DiscreteRep.{u} k G) :
    (cohomologyFunctor k G n).obj A = cohomology A.obj n :=
  rfl
end GroundTheory.ProfCoh
