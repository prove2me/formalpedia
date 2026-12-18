-- Prove2me | Theorems.hex_22.hex_33.Thm_UpperTheory_ConvolutionTheory_R2_Dat_act_nU
-- name    : UpperTheory.ConvolutionTheory.R2.Dat.act_nU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:26:19.373307+00:00
-- url     : https://prove2.me/theorems/2233e397-929f-5617-9a88-9cb3ced429e4
-- title:
--   Dat: act n U
-- statement:
--   The Dat construction uses the act n U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/ContinuousQuaternaryQuadraticForm.lean#L127-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/ContinuousQuaternaryQuadraticForm.lean#L127-L133

import Definitions.hex_21.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_EqAmOfBarEq
import Definitions.hex_31.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousQuaternaryQuadraticForm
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (D : Dat F E)
open UpperTheory.ConvolutionTheory.R2.Dat

theorem UpperTheory.ConvolutionTheory.R2.Dat.act_nU (u t : A F) (v : V4 F) : D.act (gl (nU (D.mkE u t))) v =
    ![v 0, v 1 + 2 * (u * v 2 - rt D.δ * (t * v 3)) + (u ^ 2 - rt D.δ * t ^ 2) * v 0, v 2 + u * v 0, v 3 + t * v 0] := by sorry
