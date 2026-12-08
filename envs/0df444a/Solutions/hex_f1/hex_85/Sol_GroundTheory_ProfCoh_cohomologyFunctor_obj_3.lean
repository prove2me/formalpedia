-- Prove2me | solution 3 for GroundTheory.ProfCoh.cohomologyFunctor_obj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:07:25.777623+00:00
-- url     : https://prove2.me/submissions/42467071-14fa-49fc-a742-ff16c75bc843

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold cohomologyFunctor; try unfold obj; try unfold cohomology; first | rfl | omega | ring | norm_num | simp_all | grind)
