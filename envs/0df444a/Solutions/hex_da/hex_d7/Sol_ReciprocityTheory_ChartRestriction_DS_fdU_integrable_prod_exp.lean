-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fdU_integrable_prod_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:44:01.199815+00:00
-- url     : https://prove2.me/submissions/0efa851b-89b3-4df7-9f82-7aeea0ffdf09

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_9f.hex_95.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdUpperA
import Theorems.hex_7e.hex_a9.Thm_ReciprocityTheory_ChartRestriction_DS_fdU_integrable_exp_norm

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
theorem _root_.solution {ε : Fin n → Bool} {c : ℝ} (hc : ∀ _ : PCoord ε, 0 < c) :
    Integrable (fun y : PCoord ε → ℂ => ∏ ab : PCoord ε, Real.exp (-c * ‖y ab‖)) := by
  exact Integrable.fintype_prod
    (f := fun _ (x : ℂ) => Real.exp (-c * ‖x‖)) (fun ab => fdU_integrable_exp_norm (hc ab))
end ReciprocityTheory.ChartRestriction.DS
