-- Prove2me | Theorems.hex_1d.hex_3d.Thm_UpperTheory_ConvolutionTheory_H_sandId
-- name    : UpperTheory.ConvolutionTheory.H.sandId
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:46:13.646033+00:00
-- url     : https://prove2.me/theorems/1d3d0d8b-08ea-57ae-8381-c8eecf8c04ec
-- title:
--   H: sand Id
-- statement:
--   The H construction uses the sand Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/SandId.lean#L107-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/SandId.lean#L107-L186

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_2f.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SandPS
import Definitions.hex_4e.hex_dc.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_ConstTerm
import Definitions.hex_00.hex_68.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SetIntegralCosets
import Definitions.hex_22.hex_09.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_ThPMul
import Definitions.hex_1c.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_IntegralConv
import Definitions.hex_fc.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_GapDom
import Definitions.hex_0f.hex_27.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SandId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H

theorem UpperTheory.ConvolutionTheory.H.sandId :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
      [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure], μ (integralGL F n : Set (GL (Fin n) F)) = 1 →
      ∃ ν₁ ν₂ : Fin n → ℤ, Gap n ν₁ ∧ Gap n ν₂ ∧
        vPoly n ((qF F : ℂ))⁻¹ • sand μ ν₁ ν₂ = thP μ (monomial (ν₁ + ν₂) * dPol n ((qF F : ℂ))⁻¹) := by sorry
