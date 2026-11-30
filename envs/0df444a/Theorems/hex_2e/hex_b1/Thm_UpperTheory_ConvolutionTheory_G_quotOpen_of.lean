-- Prove2me | Theorems.hex_2e.hex_b1.Thm_UpperTheory_ConvolutionTheory_G_quotOpen_of
-- name    : UpperTheory.ConvolutionTheory.G.quotOpen_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:24:14.548367+00:00
-- url     : https://prove2.me/theorems/2eb1547b-5171-40ad-879f-8b561d68b638
-- title:
--   G: quot Open of
-- statement:
--   The G construction uses the quot Open of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/QuotOpen.lean#L119-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/QuotOpen.lean#L119-L186

import Definitions.hex_83.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotStage
import Definitions.hex_95.hex_06.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology
open scoped ENNReal Pointwise
open MeasureTheory Topology UpperTheory.ConvolutionTheory.G

theorem UpperTheory.ConvolutionTheory.G.quotOpen_of :
    UpperTheory.ConvolutionTheory.G.NormEx → UpperTheory.ConvolutionTheory.G.QuotEq → UpperTheory.ConvolutionTheory.G.QuotOpen := by sorry
