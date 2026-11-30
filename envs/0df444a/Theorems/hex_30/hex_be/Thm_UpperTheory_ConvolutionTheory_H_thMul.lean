-- Prove2me | Theorems.hex_30.hex_be.Thm_UpperTheory_ConvolutionTheory_H_thMul
-- name    : UpperTheory.ConvolutionTheory.H.thMul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:49:59.844637+00:00
-- url     : https://prove2.me/theorems/30be0085-1f9d-5a98-b683-24b1218a4524
-- title:
--   H: th Mul
-- statement:
--   The H construction uses the th Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/IntegralConv.lean#L45-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/IntegralConv.lean#L45-L113

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_47.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DcoShape
import Definitions.hex_c4.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DcoVol
import Definitions.hex_1c.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_IntegralConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H

theorem UpperTheory.ConvolutionTheory.H.thMul :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
      [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] (a b : Fin n → ℤ), Antitone a → Antitone b →
      groupConv μ (th μ a) (th μ b) = th μ (a + b) := by sorry
