-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyAddEquivOfEquiv_mapAlong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:26:27.146395+00:00
-- url     : https://prove2.me/submissions/89e5e855-2703-4f76-a6c8-d71b604204d4

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_84.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Scalars
import Theorems.hex_82.hex_cb.Thm_GroundTheory_ProfCoh_homologyMap_comp_homologyAbIsoOfAbIso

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
variable {k k' G : Type u} [CommRing k] [CommRing k'] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {A : Rep.{u} k G} {A' : Rep.{u} k' G} [IsDiscreteRep A]
  [IsDiscreteRep A'] (e : A ≃+ A') (he : ∀ (g : G) (a : A), e (A.ρ g a) = A'.ρ g (e a))
namespace GroundTheory.ProfCoh
theorem _root_.solution {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →* G) (hφ : Continuous φ) {B : Rep.{u} k H} {B' : Rep.{u} k' H}
    [IsDiscreteRep B] [IsDiscreteRep B'] (eB : B ≃+ B')
    (heB : ∀ (h : H) (b : B), eB (B.ρ h b) = B'.ρ h (eB b))
    (f : Rep.res φ A ⟶ B) (f' : Rep.res φ A' ⟶ B') (hf : ∀ a : A, eB (f.hom a) = f'.hom (e a))
    (n : ℕ) (x : cohomology A n) :
    cohomologyAddEquivOfEquiv eB heB n ((cohomologyMapAlong φ hφ f n).hom x) =
      (cohomologyMapAlong φ hφ f' n).hom (cohomologyAddEquivOfEquiv e he n x) := by
  have key := homologyMap_comp_homologyAbIsoOfAbIso
    ((HomologicalComplex.shortComplexFunctor _ _ n).map (cochainsMapAlong φ hφ f))
    ((HomologicalComplex.shortComplexFunctor _ _ n).map (cochainsMapAlong φ hφ f'))
    (cochainsScAbIso e he n) (cochainsScAbIso eB heB n) (by
      ext x <;> exact Subtype.ext (funext fun _ => hf _))
  exact congrArg (fun f => f.hom x) key
end GroundTheory.ProfCoh
