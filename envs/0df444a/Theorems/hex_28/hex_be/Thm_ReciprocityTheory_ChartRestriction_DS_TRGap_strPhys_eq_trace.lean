-- Prove2me | Theorems.hex_28.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_strPhys_eq_trace
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.strPhys_eq_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:34:55.043753+00:00
-- url     : https://prove2.me/theorems/28be161e-4c9f-4bec-982a-6175768e9483
-- title:
--   TRGap: str Phys eq trace
-- statement:
--   The TRGap construction uses the str Phys eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/InvoluteFfMapsTo.lean#L93-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/InvoluteFfMapsTo.lean#L93-L106

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff
import Definitions.hex_44.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_InvoluteFfMapsTo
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.strPhys_eq_trace (k : Matrix (Fin n) (Fin n) ℂ) :
    strPhys ε k = LinearMap.trace ℂ (physFock ε)
      ((CliffordAlgebra.involute.toLinearMap ∘ₗ (ff ε k).toLinearMap).restrict (involute_ff_mapsTo k)) := by sorry
