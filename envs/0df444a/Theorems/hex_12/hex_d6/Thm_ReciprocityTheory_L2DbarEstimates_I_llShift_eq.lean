-- Prove2me | Theorems.hex_12.hex_d6.Thm_ReciprocityTheory_L2DbarEstimates_I_llShift_eq
-- name    : ReciprocityTheory.L2DbarEstimates.I.llShift_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:31:36.686403+00:00
-- url     : https://prove2.me/theorems/12d653d2-5fbf-43be-bca2-a1c2b5782137
-- title:
--   I: ll Shift eq
-- statement:
--   The I construction uses the ll Shift eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/LogLeviA.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/LogLeviA.lean#L39-L45

import Definitions.hex_e4.hex_bb.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_BergmanExistsStatement
import Definitions.hex_d2.hex_fd.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_TsupportDbSubset
import Definitions.hex_73.hex_6b.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_LogLeviA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology
open scoped ENNReal ContDiff
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.I.llShift_eq {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : -c / 2 ≤ t) : llShift c t = t + c := by sorry
