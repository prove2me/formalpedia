-- Prove2me | solution 2 for GlobalTheory.T.rowsGenus_weightedSumComparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:55:16.50675+00:00
-- url     : https://prove2.me/submissions/7148a498-f9ec-482b-b5db-3e2e9748263d

import Mathlib
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsGenusWeightedSumComparison
import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsGenusWeightedSumComparisonStatement
import Theorems.hex_56.hex_c6.Thm_GlobalTheory_RowsOrb_rowsOrbC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.TypeAsm.RowsOrbC := by
  first | exact @GlobalTheory.RowsOrb.rowsOrbC | exact GlobalTheory.RowsOrb.rowsOrbC | (intros; apply GlobalTheory.RowsOrb.rowsOrbC <;> assumption)
end _root_.GlobalTheory.T
