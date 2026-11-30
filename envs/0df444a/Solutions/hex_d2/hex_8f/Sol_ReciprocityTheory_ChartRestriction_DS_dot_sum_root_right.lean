-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.dot_sum_root_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:11:11.110161+00:00
-- url     : https://prove2.me/submissions/10c43410-f4c6-490e-af44-e0c4a6add6cf

import Definitions.hex_42.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_IsInfUnitary
import Definitions.hex_68.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_KernelLemma
import Theorems.hex_55.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_dot_root_right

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
theorem _root_.solution (u : Fin n → ℝ) (Ph : Finset (Fin n × Fin n)) :
    dot u (∑ x ∈ Ph, root x.1 x.2) = ∑ x ∈ Ph, (u x.1 - u x.2) := by
  have h := fun x : Fin n × Fin n => dot_root_right u x.1 x.2
  simp only [dot] at h ⊢
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => h x
end ReciprocityTheory.ChartRestriction.DS
