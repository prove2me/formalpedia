-- Prove2me | Theorems.hex_1a.hex_34.Thm_UpperTheory_ConvolutionTheory_H_sandPS
-- name    : UpperTheory.ConvolutionTheory.H.sandPS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:52:59.45468+00:00
-- url     : https://prove2.me/theorems/1a34ffb8-35a1-5817-9f4c-359b27dec982
-- title:
--   H: sand PS
-- statement:
--   The H construction uses the sand PS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/SandPS.lean#L304-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/SandPS.lean#L304-L319

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_47.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DcoShape
import Definitions.hex_fa.hex_94.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_EigBasis
import Definitions.hex_bb.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_VandSum
import Definitions.hex_a0.hex_c4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_Mac
import Definitions.hex_94.hex_13.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_HlEval
import Definitions.hex_fc.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_GapDom
import Definitions.hex_96.hex_45.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_PsDimDecomp
import Definitions.hex_1c.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_IntegralConv
import Definitions.hex_22.hex_09.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_ThPMul
import Definitions.hex_2f.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SandPS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H
open GroundTheory.Automorphic.HeckeAlgebra GroundTheory.Automorphic.Parabolic
noncomputable section

theorem UpperTheory.ConvolutionTheory.H.sandPS :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
      [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure], μ (integralGL F n : Set (GL (Fin n) F)) = 1 →
      ∀ ν₁ ν₂ : Fin n → ℤ, Gap n ν₁ → Gap n ν₂ → ∀ z : Fin n → ℂˣ, Function.Injective z →
      (∀ σ : Equiv.Perm (Fin n), evalAt (z ∘ σ) (dPol n ((qF F : ℂ))⁻¹) ≠ 0) → ∀ f ∈ psI F z,
        vPoly n ((qF F : ℂ))⁻¹ * ∫ g, sand μ ν₁ ν₂ g * f g ∂μ = ∫ g, thP μ (monomial (ν₁ + ν₂) * dPol n ((qF F : ℂ))⁻¹) g * f g ∂μ := by sorry
