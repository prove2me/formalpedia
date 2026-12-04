-- Prove2me | Theorems.hex_19.hex_81.Thm_UpperTheory_separableLocal_of_separableScalar
-- name    : UpperTheory.separableLocal_of_separableScalar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:03:53.688552+00:00
-- url     : https://prove2.me/theorems/1981181f-f06d-5b56-bb83-dd8666cfb2b7
-- title:
--   Upper Theory: separable Local of separable Scalar
-- statement:
--   The Upper Theory construction uses the separable Local of separable Scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/SeparableLocalOfSeparableScalar.lean#L5-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/SeparableLocalOfSeparableScalar.lean#L5-L28

import Definitions.hex_5b.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SelmerRankBoundLaurent
import Definitions.hex_22.hex_f2.Def_Development_AutomorphicArithmetic_AdelicQuotients_SeparableLocalOfSeparableScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction

theorem UpperTheory.separableLocal_of_separableScalar :
    SepSc → CentLoc → SepLoc := by sorry
