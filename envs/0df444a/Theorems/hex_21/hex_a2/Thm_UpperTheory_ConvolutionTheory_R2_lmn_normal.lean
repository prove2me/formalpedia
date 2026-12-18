-- Prove2me | Theorems.hex_21.hex_a2.Thm_UpperTheory_ConvolutionTheory_R2_lmn_normal
-- name    : UpperTheory.ConvolutionTheory.R2.lmn_normal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T22:47:04.373715+00:00
-- url     : https://prove2.me/theorems/21a25235-68ee-5d23-b556-b80415facfa6
-- title:
--   R2: lmn normal
-- statement:
--   The R2 construction uses the lmn normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/FiniteProjectionSingleSame.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/FiniteProjectionSingleSame.lean#L49-L55

import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
import Definitions.hex_2d.hex_35.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_FiniteProjectionSingleSame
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

theorem UpperTheory.ConvolutionTheory.R2.lmn_normal (g : G1 F) (a : (A F)ˣ) (ha : g 0 0 = a) :
    g = nL (g 1 0 * ((a⁻¹ : (A F)ˣ) : A F)) * mD a * nU (((a⁻¹ : (A F)ˣ) : A F) * g 0 1) := by sorry
