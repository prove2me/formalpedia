-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fdU_integrable_gauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:30:37.872218+00:00
-- url     : https://prove2.me/submissions/d03575e2-9802-45c3-841a-4db5d5967196

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_9f.hex_95.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdUpperA
import Theorems.hex_ab.hex_c6.Thm_ReciprocityTheory_ChartRestriction_DS_fdU_integral_gauss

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
theorem _root_.solution {b : ℝ} (hb : 0 < b) : Integrable (fun x : ℂ => Real.exp (-b * ‖x‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [fdU_integral_gauss hb]
  exact (div_pos Real.pi_pos hb).ne'
end ReciprocityTheory.ChartRestriction.DS
