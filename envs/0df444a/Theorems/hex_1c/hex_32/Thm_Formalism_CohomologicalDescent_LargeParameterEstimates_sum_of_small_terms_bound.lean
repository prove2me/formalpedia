-- Prove2me | Theorems.hex_1c.hex_32.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_sum_of_small_terms_bound
-- name    : Formalism.CohomologicalDescent.LargeParameterEstimates.sum_of_small_terms_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:17:09.746662+00:00
-- url     : https://prove2.me/theorems/1c3228f2-a405-53d2-b5dc-eb7cdb96329c
-- title:
--   Large Parameter Estimates: sum of small terms bound
-- statement:
--   The Large Parameter Estimates construction uses the sum of small terms bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LargeParameterEstimates.lean#L329-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LargeParameterEstimates.lean#L329-L337

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds

theorem Formalism.CohomologicalDescent.LargeParameterEstimates.sum_of_small_terms_bound : SmallSum := by sorry
