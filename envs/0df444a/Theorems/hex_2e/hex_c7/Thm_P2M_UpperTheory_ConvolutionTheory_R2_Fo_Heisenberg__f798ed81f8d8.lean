-- Prove2me | Theorems.hex_2e.hex_c7.Thm_P2M_UpperTheory_ConvolutionTheory_R2_Fo_Heisenberg__f798ed81f8d8
-- name    : P2M_UpperTheory_ConvolutionTheory_R2_Fo_Heisenberg__f798ed81f8d8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:07:26.305994+00:00
-- url     : https://prove2.me/theorems/2ec734f4-f2f7-5b90-929a-80c15bf78897
-- title:
--   P2 M Upper Theory Convolution Theory R2 Fo Heisenberg  f798ed81f8d8: P2 M Upper Theory Convolution Theory R2 Fo Heisenberg  f798ed81f8d8
-- statement:
--   The P2 M Upper Theory Convolution Theory R2 Fo Heisenberg  f798ed81f8d8 construction uses the P2 M Upper Theory Convolution Theory R2 Fo Heisenberg  f798ed81f8d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/StepInv.lean#L77-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/StepInv.lean#L77-L130

import Definitions.hex_fc.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_XApply
import Definitions.hex_80.hex_29.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_PsiShift
import Definitions.hex_87.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_QuadraticFormAddExpand
import Definitions.hex_3e.hex_75.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_WeilSignAnticommuteOperator
import Definitions.hex_ed.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_ImportsTer
import Definitions.hex_a3.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_StepInv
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Fo
open scoped Classical

theorem P2M_UpperTheory_ConvolutionTheory_R2_Fo_Heisenberg__f798ed81f8d8 :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] (D : Dat F E) (W : Weil D) (O : Ops F) (g : G1 F) w i,
    O.d w i * W.Om g = W.Om g * (cw w (g 0 0) • O.d w i + cw w (g 0 1) • O.p D.δ w i) ∧
    O.p D.δ w i * W.Om g = W.Om g * (cw w (g 1 0) • O.d w i + cw w (g 1 1) • O.p D.δ w i) := by sorry

alias «UpperTheory».«ConvolutionTheory».«R2».«Fo».«Heisenberg₂» := P2M_UpperTheory_ConvolutionTheory_R2_Fo_Heisenberg__f798ed81f8d8
