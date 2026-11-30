-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.tform_cpT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:48:09.960127+00:00
-- url     : https://prove2.me/submissions/0d255b16-44e6-4be9-8e63-01650df466bd

import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
import Theorems.hex_d6.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_tco_lTensor
import Theorems.hex_09.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_lf_repr_cm_eq
import Theorems.hex_7d.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_lf_repr_cp_star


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
variable {n : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (i a : Fin n) (y y' : TensorProduct ℂ M (Fock n)) :
    tform (cpT i a y) y' = tform y (cmT i a y') := by
  unfold tform cpT cmT
  simp only [tco_lTensor, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  congr 1
  have h1 := lf_repr_cp_star (i, a) t s
  have h2 := lf_repr_cm_eq (i, a) s t
  rw [h2, starRingEnd_apply]
  exact h1
end ReciprocityTheory.ChartRestriction.DS
