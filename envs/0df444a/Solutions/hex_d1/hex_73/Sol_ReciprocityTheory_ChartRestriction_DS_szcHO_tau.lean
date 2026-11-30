-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.szcHO_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:45:24.996483+00:00
-- url     : https://prove2.me/submissions/adb53136-4ba2-43a0-9a9d-48b49eb9e98a

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_45.hex_94.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroCayleyA
import Theorems.hex_d0.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_szc_tau_pos
import Theorems.hex_50.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_szc_tau_neg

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (k r : ℕ) (i : Fin (2 * r + k + 1)) : szcHO k r (szcTau k r i) = szcHO k r i := by
  have := i.isLt
  by_cases h : i.val < r ∨ r + k < i.val
  · unfold szcHO; rw [szc_tau_pos h]; split_ifs <;> first | rfl | omega
  · rw [szc_tau_neg h]
end ReciprocityTheory.ChartRestriction.DS
