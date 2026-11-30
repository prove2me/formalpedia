-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.gc_Ph_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:43:26.473449+00:00
-- url     : https://prove2.me/submissions/4127ce33-ac4d-421e-ae4d-7e440d8675ab

import Definitions.hex_07.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GsBasisPhys
import Definitions.hex_f1.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_BlockAnti
import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {ε : Fin n → Bool} {s : Finset (Fin (n * n))} (h : gcPh ε s = ∅) : s = (lowerWedgeAlt ε).1 := by
  unfold gcPh at h
  rw [Finset.union_eq_empty, Finset.image_eq_empty, Finset.image_eq_empty, Finset.sdiff_eq_empty_iff_subset,
    Finset.sdiff_eq_empty_iff_subset] at h
  exact Finset.Subset.antisymm h.1 h.2
end ReciprocityTheory.ChartRestriction.DS.TRGap
