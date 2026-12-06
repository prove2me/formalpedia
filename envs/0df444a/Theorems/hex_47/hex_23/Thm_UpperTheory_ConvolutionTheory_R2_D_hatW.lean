-- Prove2me | Theorems.hex_47.hex_23.Thm_UpperTheory_ConvolutionTheory_R2_D_hatW
-- name    : UpperTheory.ConvolutionTheory.R2.D.hatW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T21:15:40.729577+00:00
-- url     : https://prove2.me/theorems/47230fd8-69a3-5027-ab81-8ffdd1d2d17f
-- title:
--   D: hat W
-- statement:
--   The D construction uses the hat W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaReindexing/QuaternaryFourierEqAdelic.lean#L139-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaReindexing/QuaternaryFourierEqAdelic.lean#L139-L175

import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_Smooth
import Definitions.hex_54.hex_87.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierAdelicPi
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_b2.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_QuaternaryFourierEqAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.D.FourierTransformSplitting

theorem UpperTheory.ConvolutionTheory.R2.D.hatW :
    ∀ (F : Type) [Field F] [NumberField F] (δ : F) (φ : S4 F) (v : V4 F), δ ≠ 0 → hat (ft4 δ φ.1) v =
      ∫ z : Fin 2 → A F, hat φ.1 ![-v 1, v 0, z 0, z 1] * ψ (2 * (z 0 * v 2 - rt δ * (z 1 * v 3))) ∂(adeleMeasurePi F) := by sorry
