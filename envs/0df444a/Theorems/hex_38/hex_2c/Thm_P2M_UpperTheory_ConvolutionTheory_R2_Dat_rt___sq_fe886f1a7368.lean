-- Prove2me | Theorems.hex_38.hex_2c.Thm_P2M_UpperTheory_ConvolutionTheory_R2_Dat_rt___sq_fe886f1a7368
-- name    : P2M_UpperTheory_ConvolutionTheory_R2_Dat_rt___sq_fe886f1a7368
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T22:47:30.033775+00:00
-- url     : https://prove2.me/theorems/382c6cad-0116-520c-bdca-4640e9aae623
-- title:
--   P2 M Upper Theory Convolution Theory R2 Dat rt   sq fe886f1a7368: P2 M Upper Theory Convolution Theory R2 Dat rt   sq fe886f1a7368
-- statement:
--   The P2 M Upper Theory Convolution Theory R2 Dat rt   sq fe886f1a7368 construction uses the P2 M Upper Theory Convolution Theory R2 Dat rt   sq fe886f1a7368 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/EqAmOfBarEq.lean#L27-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/EqAmOfBarEq.lean#L27-L27

import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
import Definitions.hex_21.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_EqAmOfBarEq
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

theorem P2M_UpperTheory_ConvolutionTheory_R2_Dat_rt___sq_fe886f1a7368 : (rt D.θ : A E) ^ 2 = am E (rt D.δ) := by sorry

alias «UpperTheory».«ConvolutionTheory».«R2».«Dat».«rt_θ_sq» := P2M_UpperTheory_ConvolutionTheory_R2_Dat_rt___sq_fe886f1a7368
