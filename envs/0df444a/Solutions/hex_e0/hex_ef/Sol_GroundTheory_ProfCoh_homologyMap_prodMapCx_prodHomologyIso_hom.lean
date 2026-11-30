-- Prove2me | solution 1 for GroundTheory.ProfCoh.homologyMap_prodMapCx_prodHomologyIso_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:30:12.512133+00:00
-- url     : https://prove2.me/submissions/2c1a991b-329d-47e5-9c71-cb6df82690ea

import Mathlib
import Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
import Definitions.hex_9d.hex_be.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeMap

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
variable {k : Type u} [CommRing k]
namespace GroundTheory.ProfCoh
theorem _root_.solution {M N M' N' : CochainComplex (ModuleCat.{u} k) ℕ}
    (f : M ⟶ M') (g : N ⟶ N') (n : ℕ) :
    HomologicalComplex.homologyMap (prodMapCx f g) n ≫ (prodHomologyIso M' N' n).hom =
      (prodHomologyIso M N n).hom ≫ ModuleCat.ofHom
        ((HomologicalComplex.homologyMap f n).hom.prodMap (HomologicalComplex.homologyMap g n).hom) := by
  have e1 : prodMapCx f g ≫ prodFst M' N' = prodFst M N ≫ f := prodLift_prodFst _ _
  have e2 : prodMapCx f g ≫ prodSnd M' N' = prodSnd M N ≫ g := prodLift_prodSnd _ _
  refine ModuleCat.hom_ext (LinearMap.ext fun z => Prod.ext ?_ ?_)
  · exact hom_apply_hom_apply_eq_of_comp_eq (by
      rw [← HomologicalComplex.homologyMap_comp, e1, HomologicalComplex.homologyMap_comp]
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)) z
  · exact hom_apply_hom_apply_eq_of_comp_eq (by
      rw [← HomologicalComplex.homologyMap_comp, e2, HomologicalComplex.homologyMap_comp]
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)) z
end GroundTheory.ProfCoh
