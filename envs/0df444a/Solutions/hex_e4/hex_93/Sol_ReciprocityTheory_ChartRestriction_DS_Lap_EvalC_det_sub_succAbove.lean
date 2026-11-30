-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.det_sub_succAbove
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:43:47.812157+00:00
-- url     : https://prove2.me/submissions/69aace22-2be8-4a7c-b413-ce673b4a5c5c

import Definitions.hex_54.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMC
import Definitions.hex_25.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMD
import Theorems.hex_ca.hex_ed.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvalC_adjugate_eq_of_mul
import Theorems.hex_67.hex_96.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvalC_neg_one_pow_mul_self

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.EvalC
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
namespace ReciprocityTheory.ChartRestriction.DS.Lap.EvalC
theorem _root_.solution {m : ℕ} (g g' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (h : g' * g = 1)
    (i j : Fin (m + 1)) :
    (g.submatrix i.succAbove j.succAbove).det = (-1 : ℂ) ^ ((i : ℕ) + (j : ℕ)) * (g.det * g' j i) := by
  have h1 := Matrix.adjugate_fin_succ_eq_det_submatrix g j i
  rw [adjugate_eq_of_mul g g' h, Matrix.smul_apply, smul_eq_mul] at h1
  rw [h1, ← mul_assoc, neg_one_pow_mul_self, one_mul]
end ReciprocityTheory.ChartRestriction.DS.Lap.EvalC
