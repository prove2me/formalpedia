-- Prove2me | Theorems.hex_21.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_coordinate_eq_partial_sum_difference
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.coordinate_eq_partial_sum_difference
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:53:18.035051+00:00
-- url     : https://prove2.me/theorems/218ccc53-8820-4b6d-a4be-c5c4fd36bb5e
-- title:
--   Lem K: coordinate eq partial sum difference
-- statement:
--   The Lem K construction uses the coordinate eq partial sum difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CoordinateEqPartialSumDifference.lean#L68-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CoordinateEqPartialSumDifference.lean#L68-L78

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_a2.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KhwWeightEqOfIrr
import Definitions.hex_ae.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CoordinateEqPartialSumDifference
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.coordinate_eq_partial_sum_difference (γ : Fin n → ℝ) (a : Fin n) :
    γ a = kirrPs ((a : ℕ) + 1) γ - kirrPs (a : ℕ) γ := by sorry
