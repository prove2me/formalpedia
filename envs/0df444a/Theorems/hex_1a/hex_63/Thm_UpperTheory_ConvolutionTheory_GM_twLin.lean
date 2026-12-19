-- Prove2me | Theorems.hex_1a.hex_63.Thm_UpperTheory_ConvolutionTheory_GM_twLin
-- name    : UpperTheory.ConvolutionTheory.GM.twLin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:50:17.628153+00:00
-- url     : https://prove2.me/theorems/1a63bf4a-7156-5b07-8b75-094cad360433
-- title:
--   GM: tw Lin
-- statement:
--   The GM construction uses the tw Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/SumSmulApply.lean#L117-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/SumSmulApply.lean#L117-L128

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_7b.hex_11.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_DecayTraceClassAlt
import Definitions.hex_0c.hex_33.Def_Development_AutomorphicArithmetic_AdelicQuotients_ExistsCompactFundamentalSetOfHeightLe
import Definitions.hex_eb.hex_60.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_SumSmulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM

theorem UpperTheory.ConvolutionTheory.GM.twLin :
    TwLin := by sorry
