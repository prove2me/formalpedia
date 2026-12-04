-- Prove2me | solution 1 for GroundTheory.GroupCoh.topBack_rightUnitor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:44.500617+00:00
-- url     : https://prove2.me/submissions/fa2e204d-6188-48a4-bbf1-f5830a537fe8

import Mathlib
import Definitions.hex_d9.hex_0b.Def_GroundTheory_TateCohomology_TateCup
import Definitions.hex_66.hex_3e.Def_GroundTheory_TateCohomology_CupTateShift
import Definitions.hex_26.hex_07.Def_GroundTheory_TateCohomology_CupTateNatural
import Definitions.hex_7e.hex_4e.Def_GroundTheory_TateCohomology_CupFunctorial
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_e5.hex_25.Def_GroundTheory_ProfiniteCohomology_ClassFormations_HighFinite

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
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory MonoidalCategory groupCohomology Rep
variable {k : Type} [CommRing k] {Γ : Type} [Group Γ]
namespace GroundTheory.GroupCoh
theorem _root_.solution (A : Rep k Γ) :
    ((resFunctor (topHom Γ)).map (ρ_ (res (⊤ : Subgroup Γ).subtype A)).hom ≫
        topBackHom A).hom.toLinearMap =
      ((resFunctor (MonoidHom.id Γ)).map (resTensorHom (topHom Γ) (topBackHom A) topBackTrivialHom) ≫
        (ρ_ A).hom).hom.toLinearMap :=
  TensorProduct.ext' fun _ _ => rfl
end GroundTheory.GroupCoh
