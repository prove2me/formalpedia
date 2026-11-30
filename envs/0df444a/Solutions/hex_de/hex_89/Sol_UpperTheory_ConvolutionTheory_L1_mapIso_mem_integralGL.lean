-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.mapIso_mem_integralGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:27:08.147237+00:00
-- url     : https://prove2.me/submissions/e60d3e1b-cfea-499f-8759-4cf70b52bce4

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
variable {n : ℕ}
namespace UpperTheory.ConvolutionTheory.L1
theorem _root_.solution (c : F ≃+* F') (hv : ∀ x, c x ∈ 𝒪[F'] ↔ x ∈ 𝒪[F]) {g : GL (Fin n) F}
    (hg : g ∈ integralGL F n) : mapIso c n g ∈ integralGL F' n := by
  rw [mem_integralGL_iff] at hg ⊢
  refine ⟨fun i j => (hv _).2 (hg.1 i j), fun i j => ?_⟩
  rw [← map_inv]
  exact (hv _).2 (hg.2 i j)
end UpperTheory.ConvolutionTheory.L1
