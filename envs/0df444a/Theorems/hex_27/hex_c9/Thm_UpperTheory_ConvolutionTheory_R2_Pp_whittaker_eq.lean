-- Prove2me | Theorems.hex_27.hex_c9.Thm_UpperTheory_ConvolutionTheory_R2_Pp_whittaker_eq
-- name    : UpperTheory.ConvolutionTheory.R2.Pp.whittaker_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:48:14.854256+00:00
-- url     : https://prove2.me/theorems/27c9a995-76ea-5b82-af74-c74d1740466b
-- title:
--   Pp: whittaker eq
-- statement:
--   The Pp construction uses the whittaker eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/IsotypicQuotients/WfCusp.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/IsotypicQuotients/WfCusp.lean#L9-L22

import Definitions.hex_91.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_IsotypicQuotients_NormWfLe
import Definitions.hex_a6.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_IsotypicQuotients_WfT
import Definitions.hex_d2.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_IsotypicQuotients_WfCusp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Pp
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.AutomorphicForm

theorem UpperTheory.ConvolutionTheory.R2.Pp.whittaker_eq {F : Type} [Field F] [NumberField F] {f : GL (Fin 2) (A F) → ℂ} (hf : Lf f)
    (g : GL (Fin 2) (A F)) : whittaker f g = Wf f (aE (IdeleGroup.diagonal F (-1)) * g) := by sorry
