-- Prove2me | solution 1 for GroundTheory.ProfCoh.homologyMap_piMap_piHomologyIso_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:04.392821+00:00
-- url     : https://prove2.me/submissions/b3ffba1a-f521-4790-8281-488824f2d3a3

import Mathlib
import Definitions.hex_d9.hex_f1.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeMap
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_52.hex_f9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology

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
variable {k : Type u} [CommRing k] {ι : Type u}
namespace GroundTheory.ProfCoh
theorem _root_.solution {K K' : ι → CochainComplex (ModuleCat.{u} k) ℕ}
    (g : ∀ v, K v ⟶ K' v) (n : ℕ) :
    HomologicalComplex.homologyMap (piMap g) n ≫ (piHomologyIso K' n).hom =
      (piHomologyIso K n).hom ≫ ModuleCat.ofHom (LinearMap.pi fun v =>
        (HomologicalComplex.homologyMap (g v) n).hom.comp (LinearMap.proj v)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun h => funext fun v => ?_)
  change (HomologicalComplex.homologyMap (piProj K' v) n).hom
      ((HomologicalComplex.homologyMap (piMap g) n).hom h) =
    (HomologicalComplex.homologyMap (g v) n).hom
      ((HomologicalComplex.homologyMap (piProj K v) n).hom h)
  rw [hom_apply_hom_apply_of_comp_eq (HomologicalComplex.homologyMap_comp _ _ n).symm h,
    hom_apply_hom_apply_of_comp_eq (HomologicalComplex.homologyMap_comp _ _ n).symm h, piMap_piProj]
end GroundTheory.ProfCoh
