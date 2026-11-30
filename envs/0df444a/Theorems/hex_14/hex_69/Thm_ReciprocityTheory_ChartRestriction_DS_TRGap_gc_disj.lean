-- Prove2me | Theorems.hex_14.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gc_disj
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.gc_disj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:40:42.951356+00:00
-- url     : https://prove2.me/theorems/146944cc-6347-5a73-a5b4-7348c9658571
-- title:
--   TRGap: gc disj
-- statement:
--   The TRGap construction uses the gc disj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemHighestWeightSubIff.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemHighestWeightSubIff.lean#L39-L51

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.gc_disj (ε : Fin n → Bool) {s : Finset (Fin (n * n))} (hs : s ⊆ lfPhysModes ε) :
    Disjoint ((s \ (lowerWedgeAlt ε).1).image finProdFinEquiv.symm)
      (((lowerWedgeAlt ε).1 \ s).image fun k => ((finProdFinEquiv.symm k).2, (finProdFinEquiv.symm k).1)) := by sorry
