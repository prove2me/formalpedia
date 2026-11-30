-- Prove2me | solution 1 for CompanionTheory.RgFd.norm_twChi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:03:53.84116+00:00
-- url     : https://prove2.me/submissions/a141c7b9-5444-48d5-8e46-bb1d9c6550f2

import Definitions.hex_fc.hex_83.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_ModelFunctionsMultiply
import Definitions.hex_28.hex_43.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelTwist
import Definitions.hex_7b.hex_f2.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_CkTwist
import Theorems.hex_19.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_HW_twist_zpow_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}
namespace CompanionTheory.RgFd
theorem _root_.solution {ε : Fin n → Bool} (c : ℤ) (k : KG ε) : ‖twChi c k‖ = 1 := by
  have h := twist_zpow_star k c
  have h2 : ‖twChi c k‖ ^ 2 = 1 := by
    have := congrArg norm h
    rw [norm_mul, norm_star, norm_one] at this
    unfold twChi
    nlinarith [this]
  have h3 : 0 ≤ ‖twChi c k‖ := norm_nonneg _
  nlinarith [h2, h3]
end CompanionTheory.RgFd
