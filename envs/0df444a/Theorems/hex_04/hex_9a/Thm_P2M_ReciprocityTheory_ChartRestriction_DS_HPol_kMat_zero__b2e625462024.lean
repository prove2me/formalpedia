-- Prove2me | Theorems.hex_04.hex_9a.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_HPol_kMat_zero__b2e625462024
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_HPol_kMat_zero__b2e625462024
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:17:02.970633+00:00
-- url     : https://prove2.me/theorems/049ae522-48e1-4b7c-952b-795bc330736a
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS HPol k Mat zero  b2e625462024: P2 M Reciprocity Theory Chart Restriction DS HPol k Mat zero  b2e625462024
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS HPol k Mat zero  b2e625462024 construction uses the P2 M Reciprocity Theory Chart Restriction DS HPol k Mat zero  b2e625462024 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/HaarPolB.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/HaarPolB.lean#L17-L18

import Definitions.hex_5b.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_HaarPolA
import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_HaarPolB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HPol
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_HPol_kMat_zero__b2e625462024 (ε : Fin n → Bool) : kMat (0 : KCo ε) = 0 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«HPol».«kMat_zero'» := P2M_ReciprocityTheory_ChartRestriction_DS_HPol_kMat_zero__b2e625462024
