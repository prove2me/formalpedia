-- Prove2me | Theorems.hex_2b.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_dualV_eq_dot
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.dualV_eq_dot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:43:14.677927+00:00
-- url     : https://prove2.me/theorems/2b63f45b-d832-522b-aaac-e513824252bf
-- title:
--   TRGap: dual V eq dot
-- statement:
--   The TRGap construction uses the dual V eq dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L148-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L148-L149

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.dualV_eq_dot (w u : Fin n × Fin n → ℂ) : dualV w u = star w ⬝ᵥ u := by sorry
