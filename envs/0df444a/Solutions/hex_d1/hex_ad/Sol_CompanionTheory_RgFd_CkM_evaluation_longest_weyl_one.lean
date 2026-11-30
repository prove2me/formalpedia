-- Prove2me | solution 1 for CompanionTheory.RgFd.CkM.evaluation_longest_weyl_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:05:27.929145+00:00
-- url     : https://prove2.me/submissions/bc70d4ef-f007-4ee3-86bb-e6e311eaf60f

import Definitions.hex_fc.hex_83.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_ModelFunctionsMultiply
import Definitions.hex_c0.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelTau
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_37.hex_f1.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_CkModel
import Theorems.hex_90.hex_4a.Thm_CompanionTheory_RgFd_CkM_ev_apply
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
open CompanionTheory CompanionTheory.RgFd CompanionTheory.RgFd.CkM
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}
namespace CompanionTheory.RgFd.CkM
theorem _root_.solution {ε : Fin n → Bool} {m : Fin n → ℤ} : ev ε m (w0 ε m) = 1 := by
  rw [ev_apply]; exact highest_weight_fn_K_one ε m
end CompanionTheory.RgFd.CkM
