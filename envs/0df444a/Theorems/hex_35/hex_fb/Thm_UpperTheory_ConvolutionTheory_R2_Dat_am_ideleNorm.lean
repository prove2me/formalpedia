-- Prove2me | Theorems.hex_35.hex_fb.Thm_UpperTheory_ConvolutionTheory_R2_Dat_am_ideleNorm
-- name    : UpperTheory.ConvolutionTheory.R2.Dat.am_ideleNorm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T22:47:53.241493+00:00
-- url     : https://prove2.me/theorems/35fba1a0-4efa-5688-a41f-2d5c716bba08
-- title:
--   Dat: am idele Norm
-- statement:
--   The Dat construction uses the am idele Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/EqAmOfBarEq.lean#L118-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/EqAmOfBarEq.lean#L118-L118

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

theorem UpperTheory.ConvolutionTheory.R2.Dat.am_ideleNorm (z : (A E)ˣ) : am E ((ideleNorm F E z : (A F)ˣ) : A F) = z * D.bar z := by sorry
