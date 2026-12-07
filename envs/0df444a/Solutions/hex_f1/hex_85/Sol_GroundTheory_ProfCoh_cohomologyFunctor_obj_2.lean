-- Prove2me | solution 2 for GroundTheory.ProfCoh.cohomologyFunctor_obj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:07.409668+00:00
-- url     : https://prove2.me/submissions/9b7c1103-3a69-490e-84db-28465f22becf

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
theorem solution (n : ℕ) (A : DiscreteRep.{u} k G) :
    (cohomologyFunctor k G n).obj A = cohomology A.obj n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
