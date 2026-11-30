-- Prove2me | Theorems.hex_34.hex_d6.Thm_UpperTheory_haar_const_of_haar_exists
-- name    : UpperTheory.haar_const_of_haar_exists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:05:25.057992+00:00
-- url     : https://prove2.me/theorems/34d6947b-52d2-4a13-af2c-c2f69067ec0e
-- title:
--   Upper Theory: haar const of haar exists
-- statement:
--   The Upper Theory construction uses the haar const of haar exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/HaarConstOfHaarExists.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/HaarConstOfHaarExists.lean#L6-L8

import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SplitEquiv
import Definitions.hex_b3.hex_71.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HaarConstOfHaarExists
import Definitions.hex_84.hex_6c.Def_Development_AutomorphicArithmetic_AdelicQuotients_HaarConstOfHaarExists
import Theorems.hex_8e.hex_02.Thm_UpperTheory_Reformulated_B_Gla1_haar_const_of_haar_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open MeasureTheory Topology

theorem UpperTheory.haar_const_of_haar_exists :
    HaarEx → HaarConst := by sorry
