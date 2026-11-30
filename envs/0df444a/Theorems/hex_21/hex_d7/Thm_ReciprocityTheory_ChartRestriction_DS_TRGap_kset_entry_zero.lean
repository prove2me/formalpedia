-- Prove2me | Theorems.hex_21.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_kset_entry_zero
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.kset_entry_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:43:15.615559+00:00
-- url     : https://prove2.me/theorems/21d7cef7-af5f-5dbc-bb9d-66a178d3e228
-- title:
--   TRGap: kset entry zero
-- statement:
--   The TRGap construction uses the kset entry zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L11-L22

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.kset_entry_zero {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) {i j : Fin n}
    (h : ε i ≠ ε j) : k i j = 0 := by sorry
