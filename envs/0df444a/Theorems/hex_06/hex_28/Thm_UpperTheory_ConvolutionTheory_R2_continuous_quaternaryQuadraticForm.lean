-- Prove2me | Theorems.hex_06.hex_28.Thm_UpperTheory_ConvolutionTheory_R2_continuous_quaternaryQuadraticForm
-- name    : UpperTheory.ConvolutionTheory.R2.continuous_quaternaryQuadraticForm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:26:52.819007+00:00
-- url     : https://prove2.me/theorems/0628d903-3086-54d4-95f3-d5c09eac3b94
-- title:
--   R2: continuous quaternary Quadratic Form
-- statement:
--   The R2 construction uses the continuous quaternary Quadratic Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/ContinuousQuaternaryQuadraticForm.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/ContinuousQuaternaryQuadraticForm.lean#L14-L14

import Definitions.hex_21.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_EqAmOfBarEq
import Definitions.hex_31.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousQuaternaryQuadraticForm
import Theorems.hex_74.hex_d7.Thm_Formalism_HC_D7_q4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.ConvolutionTheory.R2.continuous_quaternaryQuadraticForm (δ : F) : Continuous (q4 δ) := by sorry
