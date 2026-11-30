-- Prove2me | Theorems.hex_39.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_trace_eq_add_of_isCompl
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.trace_eq_add_of_isCompl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:57:09.442838+00:00
-- url     : https://prove2.me/theorems/39cb1911-a2a5-53db-b07c-2e51edeeab28
-- title:
--   TRGap: trace eq add of is Compl
-- statement:
--   The TRGap construction uses the trace eq add of is Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TraceEqTraceRestrictOfRangeLe.lean#L24-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TraceEqTraceRestrictOfRangeLe.lean#L24-L41

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Trace
import Definitions.hex_48.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TraceEqTraceRestrictOfRangeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.trace_eq_add_of_isCompl (f : Y →ₗ[ℂ] Y) {K R : Submodule ℂ Y} (hKR : IsCompl K R)
    (hK : ∀ x ∈ K, f x ∈ K) (hR : ∀ x ∈ R, f x ∈ R) :
    LinearMap.trace ℂ Y f = LinearMap.trace ℂ K (f.restrict hK) + LinearMap.trace ℂ R (f.restrict hR) := by sorry
