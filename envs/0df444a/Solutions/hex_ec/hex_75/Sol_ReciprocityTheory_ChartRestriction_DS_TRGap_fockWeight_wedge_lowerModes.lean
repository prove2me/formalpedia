-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.fockWeight_wedge_lowerModes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:43:11.137607+00:00
-- url     : https://prove2.me/submissions/f267a0ba-f61a-463c-9201-1b5c2c7ea66e

import Definitions.hex_07.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GsBasisPhys
import Definitions.hex_f1.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_BlockAnti
import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff
import Theorems.hex_61.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_coord_wt_eq
import Theorems.hex_9a.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_lowerWedge_weight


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
theorem _root_.solution (ε : Fin n → Bool) : fockWt ε (lowerWedgeAlt ε).1 = rhoHol ε - rhoN ε :=
  (coord_wt_eq ε (lowerWedge_weight ε) (by simp)).symm
end ReciprocityTheory.ChartRestriction.DS.TRGap
