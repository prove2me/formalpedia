-- Prove2me | Theorems.hex_01.hex_40.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gc_phSum
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.gc_phSum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:40:28.459586+00:00
-- url     : https://prove2.me/theorems/01405ef1-fa51-55b8-b03a-7642fad3571c
-- title:
--   TRGap: gc ph Sum
-- statement:
--   The TRGap construction uses the gc ph Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemHighestWeightSubIff.lean#L79-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemHighestWeightSubIff.lean#L79-L95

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.gc_phSum (ε : Fin n → Bool) {s : Finset (Fin (n * n))} (hs : s ⊆ lfPhysModes ε) :
    phSum (gcPh ε s) = ∑ k ∈ s \ (lowerWedgeAlt ε).1, modeWt ε (finProdFinEquiv.symm k) -
      ∑ k ∈ (lowerWedgeAlt ε).1 \ s, modeWt ε (finProdFinEquiv.symm k) := by sorry
