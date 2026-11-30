-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.card_Qp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:15:15.580631+00:00
-- url     : https://prove2.me/submissions/0f9aa40a-3c25-45e8-adce-2c195c8e32b0

import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Definitions.hex_81.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQA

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
theorem _root_.solution (ε : Fin n → Bool) : Fintype.card (Qp ε) = n * (n - 1) / 2 := by
  exact card_qp_eq_mul_pred_div_two ε
end ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
