-- Prove2me | solution 1 for GroundTheory.ProfCoh.localCochains_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:04.533504+00:00
-- url     : https://prove2.me/submissions/c90f3f66-4e3e-48a7-b50b-e22c0d162f2d

import Mathlib
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_48.hex_11.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_Colimit
import Theorems.hex_8b.hex_15.Thm_GroundTheory_ProfCoh_localUnitsMor_injective
import Theorems.hex_ef.hex_d9.Thm_GroundTheory_ProfCoh_localDecompHom_surjective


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
open CategoryTheory IsDedekindDomain NumberField IntermediateField GroundTheory.Global
  GroundTheory.Global.SemiLocal FiniteSubfield
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
variable (F : FiniteSubfield) [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (m : ℕ) : Function.Injective ((localCochainsInfl ι F).f m).hom := by
  intro y y' h
  apply (ModuleCat.mono_iff_injective ((cochainsComplexι (localLevelRep ι F)).f m)).1 inferInstance
  funext τ
  obtain ⟨σ, rfl⟩ : ∃ σ : Fin m → Gal(AlgebraicClosure (v.adicCompletion K.1)/v.adicCompletion K.1),
      (fun i ↦ localDecompHom ι F (σ i)) = τ :=
    ⟨fun i ↦ Function.surjInv (localDecompHom_surjective ι F) (τ i),
      funext fun i ↦ Function.surjInv_eq (localDecompHom_surjective ι F) (τ i)⟩
  have h1 := congrFun (congrArg (fun c ↦ ((cochainsComplexι
    (galUnitsZ (v.adicCompletion K.1) (AlgebraicClosure (v.adicCompletion K.1)))).f m).hom c) h) σ
  exact localUnitsMor_injective ι F h1
end GroundTheory.ProfCoh
