-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.abs_sum_pev_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:36:26.769869+00:00
-- url     : https://prove2.me/submissions/fc38c0db-8a99-43eb-8e64-a1a2955c6ec6

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
import Theorems.hex_da.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_sum_pev_neg
import Theorems.hex_6c.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_sum_max_pev
import Theorems.hex_31.hex_08.Thm_ReciprocityTheory_ChartRestriction_DS_sum_pos_pev_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} (z : PCoord ε → ℂ) (S : Finset (Fin n)) :
    |∑ s ∈ S, pev z s| ≤ rhoP z / 2 := by
  have hup : ∀ T : Finset (Fin n), ∑ s ∈ T, pev z s ≤ rhoP z / 2 := by
    intro T
    calc ∑ s ∈ T, pev z s ≤ ∑ s ∈ T, max (pev z s) 0 := Finset.sum_le_sum (fun s _ => le_max_left _ _)
      _ ≤ ∑ s, max (pev z s) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun s _ _ => le_max_right _ _)
      _ = _ := sum_max_pev z
      _ ≤ rhoP z / 2 := sum_pos_pev_le z
  have hdown : ∀ T : Finset (Fin n), ∑ s ∈ T, -pev z s ≤ rhoP z / 2 := by
    intro T
    calc ∑ s ∈ T, -pev z s ≤ ∑ s ∈ T, max (-pev z s) 0 := Finset.sum_le_sum (fun s _ => le_max_left _ _)
      _ ≤ ∑ s, max (-pev z s) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun s _ _ => le_max_right _ _)
      _ = ∑ s, max (pev z s) 0 := sum_pev_neg z (fun x => max x 0)
      _ = _ := sum_max_pev z
      _ ≤ rhoP z / 2 := sum_pos_pev_le z
  rw [abs_le]
  constructor
  · have e := hdown S
    rw [Finset.sum_neg_distrib] at e
    linarith
  · exact hup S
end ReciprocityTheory.ChartRestriction.DS
