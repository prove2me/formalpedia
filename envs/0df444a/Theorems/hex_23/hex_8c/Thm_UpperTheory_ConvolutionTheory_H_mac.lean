-- Prove2me | Theorems.hex_23.hex_8c.Thm_UpperTheory_ConvolutionTheory_H_mac
-- name    : UpperTheory.ConvolutionTheory.H.mac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:49:59.936789+00:00
-- url     : https://prove2.me/theorems/238cee6e-0c18-5501-abd6-e8242194a811
-- title:
--   H: mac
-- statement:
--   The H construction uses the mac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/Mac.lean#L7-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/Mac.lean#L7-L36

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_c4.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DcoVol
import Definitions.hex_47.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DcoShape
import Definitions.hex_a0.hex_c4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_Mac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H

theorem UpperTheory.ConvolutionTheory.H.mac :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
      [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] (z : Fin n → ℂˣ) (a : Fin n → ℤ), Antitone a →
      vPoly n ((qF F : ℂ))⁻¹ * ∫ g, th μ a g * zonalSpherical μ z g ∂μ = evalAt z (hlR ((qF F : ℂ))⁻¹ a) := by sorry
