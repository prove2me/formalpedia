-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.isHCParam_lamT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:57:49.775829+00:00
-- url     : https://prove2.me/submissions/2110d633-5efb-4759-9dec-a2fc4950c7c5

import Definitions.hex_8e.hex_de.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdDefs
import Definitions.hex_51.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdSubLtEqFactorial
import Theorems.hex_e7.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_lamT_apply
import Theorems.hex_02.hex_28.Thm_ReciprocityTheory_ChartRestriction_DS_strictAnti_lamT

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
theorem _root_.solution {lam : Fin n → ℝ} (hlam : IsHCParam lam) (t : ℕ) : IsHCParam (lamT lam t) := by
  refine ⟨strictAnti_lamT hlam.1 t, fun a => ?_⟩
  obtain ⟨m, hm⟩ := hlam.2 a
  refine ⟨m + (t : ℤ) * ((n : ℤ) - 1 - ((a : ℕ) : ℤ)), ?_⟩
  rw [lamT_apply]
  push_cast
  linear_combination hm
end ReciprocityTheory.ChartRestriction.DS
