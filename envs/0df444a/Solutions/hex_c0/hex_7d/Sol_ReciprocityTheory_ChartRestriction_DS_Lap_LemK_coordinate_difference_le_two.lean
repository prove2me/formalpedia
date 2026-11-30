-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.coordinate_difference_le_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:46:07.45114+00:00
-- url     : https://prove2.me/submissions/49023886-07e7-44da-9cfa-cf994aff07c8

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_a2.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KhwWeightEqOfIrr
import Definitions.hex_ae.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CoordinateEqPartialSumDifference
import Theorems.hex_21.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_coordinate_eq_partial_sum_difference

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
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (γ : Fin n → ℝ) (hγ : ∀ k, -1 ≤ kirrPs k γ ∧ kirrPs k γ ≤ 0) (a b : Fin n) :
    |γ a - γ b| ≤ 2 := by
  have h1 := coordinate_eq_partial_sum_difference γ a
  have h2 := coordinate_eq_partial_sum_difference γ b
  have a1 := hγ ((a : ℕ) + 1)
  have a0 := hγ (a : ℕ)
  have b1 := hγ ((b : ℕ) + 1)
  have b0 := hγ (b : ℕ)
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a0.1, a0.2, b1.1, b1.2, b0.1, b0.2]
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
