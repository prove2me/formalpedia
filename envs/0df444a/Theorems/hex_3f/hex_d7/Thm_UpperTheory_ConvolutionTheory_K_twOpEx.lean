-- Prove2me | Theorems.hex_3f.hex_d7.Thm_UpperTheory_ConvolutionTheory_K_twOpEx
-- name    : UpperTheory.ConvolutionTheory.K.twOpEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:28:42.577841+00:00
-- url     : https://prove2.me/theorems/3fd7ea81-6fd6-5767-8756-899e3b98120a
-- title:
--   K: tw Op Ex
-- statement:
--   The K construction uses the tw Op Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/TwOpEx.lean#L8-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/TwOpEx.lean#L8-L44

import Definitions.hex_e9.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QmapPres
import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
import Definitions.hex_ef.hex_ff.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_TwOpEx
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalProjection PositivityTheory.Rg.Tf.Core UpperTheory.ConvolutionTheory.K
open scoped InnerProductSpace

theorem UpperTheory.ConvolutionTheory.K.twOpEx :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (e : G1 K n ≃ₜ* G1 K n), (∀ g, e g ∈ Gam K n ↔ g ∈ Gam K n) → MeasurePreserving e μ μ →
      ∃ U : L2 μ →L[ℂ] L2 μ,
        (∀ φ : L2 μ, (U φ : RightCosetSpace (Gam K n) → ℂ) =ᵐ[quotientMeasure (Gam K n) μ]
          fun y => (φ : RightCosetSpace (Gam K n) → ℂ) (mk (Gam K n) (e.symm (Quotient.out y)))) ∧
        ∀ φ : L2 μ, (ContinuousLinearMap.adjoint U φ : RightCosetSpace (Gam K n) → ℂ) =ᵐ[quotientMeasure (Gam K n) μ]
          fun y => (φ : RightCosetSpace (Gam K n) → ℂ) (mk (Gam K n) (e (Quotient.out y))) := by sorry
