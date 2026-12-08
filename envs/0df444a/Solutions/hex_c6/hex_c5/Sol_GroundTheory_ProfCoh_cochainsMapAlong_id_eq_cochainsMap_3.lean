-- Prove2me | solution 3 for GroundTheory.ProfCoh.cochainsMapAlong_id_eq_cochainsMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:12:46.616594+00:00
-- url     : https://prove2.me/submissions/14451fab-3e65-4f3b-a950-3fbce77a1377

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
theorem solution (f : A ⟶ B) :
    cochainsMapAlong (MonoidHom.id G) continuous_id f = cochainsMap f := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold cochainsMapAlong; try unfold MonoidHom.id; try unfold continuous_id; first | rfl | ring | abel | norm_num | simp_all | grind)
