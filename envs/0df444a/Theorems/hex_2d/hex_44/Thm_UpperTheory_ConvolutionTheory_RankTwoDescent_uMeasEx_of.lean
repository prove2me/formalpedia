-- Prove2me | Theorems.hex_2d.hex_44.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_uMeasEx_of
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.uMeasEx_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:56:00.640691+00:00
-- url     : https://prove2.me/theorems/2d44ca51-39c9-52bf-9946-ff99318252f9
-- title:
--   Rank Two Descent: u Meas Ex of
-- statement:
--   The Rank Two Descent construction uses the u Meas Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/UMeasEx.lean#L69-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/UMeasEx.lean#L69-L98

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_ae.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_UMeasEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global UpperTheory.ConvolutionTheory.R2
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.RankTwoDescent

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.uMeasEx_of :
    UMeasEx := by sorry
