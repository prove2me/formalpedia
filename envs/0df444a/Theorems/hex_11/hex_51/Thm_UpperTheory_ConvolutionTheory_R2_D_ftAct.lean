-- Prove2me | Theorems.hex_11.hex_51.Thm_UpperTheory_ConvolutionTheory_R2_D_ftAct
-- name    : UpperTheory.ConvolutionTheory.R2.D.ftAct
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:46:10.996508+00:00
-- url     : https://prove2.me/theorems/1151151a-74f8-593c-b729-0e8f5ba41458
-- title:
--   D: ft Act
-- statement:
--   The D construction uses the ft Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaReindexing/FtAct.lean#L10-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaReindexing/FtAct.lean#L10-L58

import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_Smooth
import Definitions.hex_a7.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_ActMat
import Definitions.hex_ac.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_MeasAct
import Definitions.hex_ea.hex_a2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_FtAct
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

theorem UpperTheory.ConvolutionTheory.R2.D.ftAct :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (D : Dat F E) (h : GL (Fin 2) (A E)) (φ : S4 F) (v : V4 F),
    ft4 D.δ (fun y => φ.1 (D.act h⁻¹ y)) v = ((ab (nu F h) ^ 2 : ℝ) : ℂ) * ft4 D.δ φ.1 (fun i => (nu F h : A F) * D.act h⁻¹ v i) := by sorry
