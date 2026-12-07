-- Prove2me | solution 2 for GroundTheory.ProfCoh.cohomologyInfl_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:37:11.749337+00:00
-- url     : https://prove2.me/submissions/dcf7e10b-7740-4bb0-977a-9f421cf66a12

import Mathlib
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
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
open CategoryTheory
universe u
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
variable [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
variable (A : Rep.{u} k G) [IsDiscreteRep A]
theorem solution (N : Subgroup G) [N.Normal] (n : ℕ) :
    cohomologyInfl A N n = cohomologyMapAlong (QuotientGroup.mk' N) (continuous_quotientGroup_mk' N)
      (Rep.ofHom (A.ρ.quotientToInvariants_lift N)) n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
