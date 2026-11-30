-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_mackeyEquiv_apply___efd2e702e858
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:47:44.211359+00:00
-- url     : https://prove2.me/submissions/68baed07-b62d-4f7f-b9e4-129a6f9afd51

import Mathlib
import Definitions.hex_b0.hex_a0.Def_GroundTheory_ProfiniteCohomology_MackeyDefs
import Definitions.hex_f3.hex_c9.Def_GroundTheory_ProfiniteCohomology_MackeyFormula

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
open CategoryTheory Limits
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (U : Subgroup G) (ι : H →* G) (N : Rep.{u} k U)
namespace GroundTheory.ProfCoh
theorem _root_.solution (f : Rep.coind U.subtype N) (h₀ : H) (d : MackeyDoubleCoset U ι) :
    mackeyEquiv U ι N ((Rep.coind U.subtype N).ρ (ι h₀) f) d =
      (mackeySummand U ι N d.out).ρ h₀ (mackeyEquiv U ι N f d) :=
  Rep.hom_comm_apply (mackeyProj U ι N d.out) h₀ f
end GroundTheory.ProfCoh
