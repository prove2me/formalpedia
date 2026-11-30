-- Prove2me | Theorems.hex_2a.hex_29.Thm_PositivityTheory_KB_sWtOdd_of
-- name    : PositivityTheory.KB.sWtOdd_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:49:11.222496+00:00
-- url     : https://prove2.me/theorems/2a29fef2-bc90-5d9b-938e-b8c0cdf1e9cf
-- title:
--   KB: s Wt Odd of
-- statement:
--   The KB construction uses the s Wt Odd of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddWeightCycles/SWtOddOf.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddWeightCycles/SWtOddOf.lean#L8-L9

import Definitions.hex_15.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SwtAll
import Definitions.hex_10.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_AevApply
import Definitions.hex_0e.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_Weights
import Definitions.hex_45.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_SWtOddOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KB
open BlockInvariants BlockEvaluationBounds

theorem PositivityTheory.KB.sWtOdd_of : SChain → SEv → SPsi → SStokes → SWtOdd := by sorry
