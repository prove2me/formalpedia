-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyInnerConj_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:41:22.367173+00:00
-- url     : https://prove2.me/submissions/4f02080b-9e9f-4388-9e70-ffaf16084dbe

import Mathlib
import Definitions.hex_7f.hex_41.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_CohomologyCoindCokernelIsoHom
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Theorems.hex_1a.hex_b6.Thm_P2M_GroundTheory_ProfCoh___comp_cohomologyInnerConj_242c6d63b617
import Theorems.hex_4a.hex_f8.Thm_GroundTheory_ProfCoh_cochainsComplex_d_zero_apply
import Theorems.hex_4a.hex_0e.Thm_GroundTheory_ProfCoh_iCycles_injective
import Theorems.hex_29.hex_3d.Thm_P2M_GroundTheory_ProfCoh_homology__surjective_f0458ff33caf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GroundTheory.ProfCoh.δ_comp_cohomologyInnerConj

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k Γ : Type u} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
namespace GroundTheory.ProfCoh
theorem _root_.solution (A : Rep.{u} k Γ) [IsDiscreteRep A] (g : Γ) :
    cohomologyInnerConj A 0 g = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := homologyπ_surjective (cochainsComplex A) 0 x
  change (cohomologyInnerConj A 0 g).hom ((cohomologyπ A 0).hom z) = (cohomologyπ A 0).hom z
  let φ := cochainsMapAlong (innerConjHom g) (continuous_innerConjHom g) (innerConjMor A g)
  let K := cochainsComplex A
  have naturality : (HomologicalComplex.homologyMap φ 0).hom ((K.homologyπ 0).hom z) =
      (K.homologyπ 0).hom ((HomologicalComplex.cyclesMap φ 0).hom z) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.homologyπ_naturality]
    rfl
  change (HomologicalComplex.homologyMap φ 0).hom ((K.homologyπ 0).hom z) = (K.homologyπ 0).hom z
  rw [naturality]
  congr 1
  apply iCycles_injective (cochainsComplex A) 0
  rw [show (K.iCycles 0).hom ((HomologicalComplex.cyclesMap φ 0).hom z) =
      (φ.f 0).hom ((K.iCycles 0).hom z) from
    congrArg (fun f => ModuleCat.Hom.hom f z) (HomologicalComplex.cyclesMap_i φ 0)]
  set c := ((cochainsComplex A).iCycles 0).hom z
  have hd : ((cochainsComplex A).d 0 1).hom c = 0  := by
    change ((K.d 0 1).hom ((K.iCycles 0).hom z)) = 0
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, K.iCycles_d, ModuleCat.hom_zero, LinearMap.zero_apply]
  have hfix : A.ρ g (c.1 Fin.elim0) = c.1 Fin.elim0 := by
    have h1 := congrArg (fun c' : locallyConstantCochains A 1 => c'.1 fun _ => g) hd
    have h2 := cochainsComplex_d_zero_apply A c (fun _ => g)
    have h3 := h2.symm.trans h1
    exact sub_eq_zero.1 h3
  apply Subtype.ext
  funext x
  change A.ρ g (c.1 (⇑(innerConjHom g) ∘ x)) = c.1 x
  rw [Subsingleton.elim (⇑(innerConjHom g) ∘ x) Fin.elim0, Subsingleton.elim x Fin.elim0, hfix]
end GroundTheory.ProfCoh
