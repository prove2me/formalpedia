-- Prove2me | solution 1 for GroundTheory.ProfCoh.unitHom_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:23:40.636926+00:00
-- url     : https://prove2.me/submissions/65547365-d82b-4a92-820b-07d3d1835ab2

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
namespace GroundTheory.ProfCoh
theorem _root_.solution (A : Rep.{u} k H) (a : A) (ha : ∀ g : H, A.ρ g a = a) (c : k) :
    (unitHom A a ha).hom c = c • a :=
  rfl
end GroundTheory.ProfCoh
