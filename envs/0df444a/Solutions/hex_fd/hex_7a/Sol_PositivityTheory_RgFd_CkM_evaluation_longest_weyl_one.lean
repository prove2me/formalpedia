-- Prove2me | solution 1 for PositivityTheory.RgFd.CkM.evaluation_longest_weyl_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:18:25.299265+00:00
-- url     : https://prove2.me/submissions/9da47c55-5266-4ee8-83d2-ac1b8be6cb84

import Definitions.hex_5e.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_ModelFunctionsMultiply
import Definitions.hex_c0.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelTau
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_36.hex_cc.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_CkModel
import Theorems.hex_27.hex_88.Thm_PositivityTheory_RgFd_CkM_ev_apply
import Theorems.hex_20.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_HW_highest_weight_fn_K_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgFd PositivityTheory.RgFd.CkM
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}
namespace PositivityTheory.RgFd.CkM
theorem _root_.solution {ε : Fin n → Bool} {m : Fin n → ℤ} : ev ε m (w0 ε m) = 1 := by
  rw [ev_apply]; exact highest_weight_fn_K_one ε m
end PositivityTheory.RgFd.CkM
