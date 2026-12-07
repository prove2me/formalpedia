-- Prove2me | Theorems.hex_40.hex_b6.Thm_UpperTheory_ConvolutionTheory_R2_specialLinear_mul_entry
-- name    : UpperTheory.ConvolutionTheory.R2.specialLinear_mul_entry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:59:58.523774+00:00
-- url     : https://prove2.me/theorems/40b6242a-a72a-52d1-bf61-191fcba7064f
-- title:
--   R2: special Linear mul entry
-- statement:
--   The R2 construction uses the special Linear mul entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/ContinuousAdelicGL2OfContinuousEntries.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/ContinuousAdelicGL2OfContinuousEntries.lean#L20-L21

import Definitions.hex_ac.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaLiftTrivialOrbitTermsVanish
import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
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

theorem UpperTheory.ConvolutionTheory.R2.specialLinear_mul_entry (g h : G1 F) (i j : Fin 2) : (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by sorry
