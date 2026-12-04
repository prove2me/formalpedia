-- Prove2me | Theorems.hex_3b.hex_94.Thm_GlobalTheory_greedy_splitting_exists
-- name    : GlobalTheory.greedy_splitting_exists
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T01:07:51.418676+00:00
-- url     : https://prove2.me/theorems/3b942a66-3cff-4af1-962f-a8adfabb8220
-- title:
--   Global Theory: greedy splitting exists
-- statement:
--   The Global Theory construction uses the greedy splitting exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/GreedySplittingPrincipalTorusExists.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/GreedySplittingPrincipalTorusExists.lean#L15-L21

import Mathlib
import Definitions.hex_d5.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitSt
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_93.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsBasisSpanEqOfDiscrete
import Definitions.hex_8f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_PrincipalTorusEqZeroOfImLattice
import Definitions.hex_0a.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsShortIndependentIsU
import Definitions.hex_e2.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsShortIntegersSpan
import Definitions.hex_9f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ThickSplitRealSpanBot
import Definitions.hex_23.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_DivSqLeOfForallDivAddSqLe
import Definitions.hex_2f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_GreedySplittingPrincipalTorusExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory

theorem GlobalTheory.greedy_splitting_exists : SplitStatement := by sorry
