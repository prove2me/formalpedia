-- Prove2me | Theorems.hex_1f.hex_e6.Thm_UpperTheory_ConvolutionTheory_Dp_locIff
-- name    : UpperTheory.ConvolutionTheory.Dp.locIff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T02:08:00.332967+00:00
-- url     : https://prove2.me/theorems/1fe6997a-8094-54aa-a7b7-b9e1e3e7df91
-- title:
--   Dp: loc Iff
-- statement:
--   The Dp construction uses the loc Iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/LocIff.lean#L55-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/LocIff.lean#L55-L127

import Definitions.hex_ad.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocalRepresentationL2
import Definitions.hex_7f.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocEmb
import Definitions.hex_8f.hex_f5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocFlath
import Definitions.hex_ad.hex_97.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_FixedDense
import Definitions.hex_0f.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_AwayPartMulIotaWPart
import Definitions.hex_46.hex_81.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory.CuspRep (CuspSub GA Af Ad finGL locGL)
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V
set_option maxHeartbeats 800000
open PositivityTheory.Rg.Rs.C3.Fl

theorem UpperTheory.ConvolutionTheory.Dp.locIff :
    UpperTheory.ConvolutionTheory.Dp.LocIff := by sorry
