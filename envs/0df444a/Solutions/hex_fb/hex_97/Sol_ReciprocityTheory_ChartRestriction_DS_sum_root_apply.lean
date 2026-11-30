-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.sum_root_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:01:06.078847+00:00
-- url     : https://prove2.me/submissions/a33a882b-4049-4e38-9210-7c26daf48e19

import Definitions.hex_42.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_IsInfUnitary
import Definitions.hex_68.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_KernelLemma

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (Ph : Finset (Fin n × Fin n)) (c : Fin n) :
    (∑ x ∈ Ph, root x.1 x.2) c =
      ((Ph.filter fun x => x.1 = c).card : ℝ) - ((Ph.filter fun x => x.2 = c).card : ℝ) := by
  rw [Finset.sum_apply]
  simp only [root, Pi.sub_apply, Finset.sum_sub_distrib, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x.1 = c
    · rw [h]; simp
    · have h' : ¬ c = x.1 := fun e => h e.symm
      simp [Pi.single_apply, h, h']
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x.2 = c
    · rw [h]; simp
    · have h' : ¬ c = x.2 := fun e => h e.symm
      simp [Pi.single_apply, h, h']
end ReciprocityTheory.ChartRestriction.DS
