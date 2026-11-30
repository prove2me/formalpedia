-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.exists_unit_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:27:05.63279+00:00
-- url     : https://prove2.me/submissions/f6189d0c-05b5-4727-bfd9-9500cc16c2a8

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_f4.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SphIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel
open GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.Spherical
open GroundTheory.Automorphic.HeckeAlgebra
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1
variable {F F' : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
namespace UpperTheory.ConvolutionTheory.L1
theorem _root_.solution (c : F ≃+* F') (hv : ∀ x, c x ∈ 𝒪[F'] ↔ x ∈ 𝒪[F]) :
    ∃ u : (𝒪[F'])ˣ, c (uniformizer F : F) = (uniformizer F' : F') * ((u : 𝒪[F']) : F') := by
  have h1 : Irreducible (intEquiv c hv (uniformizer F)) :=
    (MulEquiv.irreducible_iff (intEquiv c hv)).2 (irreducible_uniformizer F)
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible _ (irreducible_uniformizer F') h1
  exact ⟨u, (congrArg Subtype.val hu).symm⟩
end UpperTheory.ConvolutionTheory.L1
