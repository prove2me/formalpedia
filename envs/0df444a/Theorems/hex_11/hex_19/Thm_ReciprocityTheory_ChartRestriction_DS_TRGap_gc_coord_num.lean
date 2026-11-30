-- Prove2me | Theorems.hex_11.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gc_coord_num
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.gc_coord_num
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:40:16.99996+00:00
-- url     : https://prove2.me/theorems/11195c59-c8c8-52e0-b265-d3eb906545d5
-- title:
--   TRGap: gc coord num
-- statement:
--   The TRGap construction uses the gc coord num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemHighestWeightSubIff.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemHighestWeightSubIff.lean#L12-L20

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.gc_coord_num (x : Fin n × Fin n) (s : Finset (Fin (n * n))) :
    (fockBasis n).coord s ∘ₗ (cpFock x.1 x.2 ∘ₗ cmFock x.1 x.2) =
      (if finProdFinEquiv x ∈ s then (1 : ℂ) else 0) • (fockBasis n).coord s := by sorry
