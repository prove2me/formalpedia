-- Prove2me | solution 2 for GroundTheory.ProfCoh.cochainsComplex_X
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:50:45.144193+00:00
-- url     : https://prove2.me/submissions/bb8a4c7a-f908-4297-b65f-5804fa685d41

import Mathlib
import Definitions.hex_ed.hex_d8.Def_GroundTheory_ProfiniteCohomology_DiscreteModules_IsDiscreteRepIffForallExistsOpenNormalSubgroup
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
variable [IsTopologicalGroup G]
theorem solution (A : Rep.{u} k G) [IsDiscreteRep A] (n : ℕ) :
    (cochainsComplex A).X n = ModuleCat.of k (locallyConstantCochains A n) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
