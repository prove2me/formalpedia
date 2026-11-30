-- Prove2me | Theorems.hex_24.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_subgroupData_term_bd
-- name    : ReciprocityTheory.ChartRestriction.DS.Xi.subgroupData.term_bd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T09:49:34.141903+00:00
-- url     : https://prove2.me/theorems/247691a3-a562-440c-9963-b8812b0b0d16
-- title:
--   subgroup Data: term bd
-- statement:
--   The subgroup Data construction uses the term bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TailIntegrals/PolynomialGrowthIntegrals.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TailIntegrals/PolynomialGrowthIntegrals.lean#L16-L22

import Definitions.hex_13.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_TailInt
import Definitions.hex_95.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_PolynomialGrowthIntegrals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi
open ReciprocityTheory.ChartRestriction.DS.Xi.subgroupData

theorem ReciprocityTheory.ChartRestriction.DS.Xi.subgroupData.term_bd {z : ℂ} {w d la W D : ℝ} (hz : ‖z‖ ≤ la) (hw : |w| ≤ W) (hD : 0 < D) (hd : D ≤ |d|) :
    ‖z * (w : ℂ) / (d : ℂ)‖ ≤ la * W / D := by sorry
