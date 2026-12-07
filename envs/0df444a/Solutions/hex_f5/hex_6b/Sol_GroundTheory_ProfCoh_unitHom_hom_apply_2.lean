-- Prove2me | solution 2 for GroundTheory.ProfCoh.unitHom_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:36:23.93334+00:00
-- url     : https://prove2.me/submissions/f39775e3-bff3-4fcb-9087-05a64223745e

import Mathlib
import Definitions.hex_88.hex_9d.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_InducedDual
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Definitions.hex_fa.hex_00.Def_GroundTheory_ProfiniteCohomology_CupProducts_CohomologyMapRightUnitorCupUnitClass
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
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
variable {k H : Type u} [CommRing k] [Group H]
theorem solution (A : Rep.{u} k H) (a : A) (ha : ∀ g : H, A.ρ g a = a) (c : k) :
    (unitHom A a ha).hom c = c • a := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
