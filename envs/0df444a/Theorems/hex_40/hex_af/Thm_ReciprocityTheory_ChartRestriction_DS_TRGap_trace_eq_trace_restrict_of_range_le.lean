-- Prove2me | Theorems.hex_40.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_trace_eq_trace_restrict_of_range_le
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.trace_eq_trace_restrict_of_range_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:57:13.715965+00:00
-- url     : https://prove2.me/theorems/40af7e3d-4e71-4efe-b940-f023f9ef435c
-- title:
--   TRGap: trace eq trace restrict of range le
-- statement:
--   The TRGap construction uses the trace eq trace restrict of range le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TraceEqTraceRestrictOfRangeLe.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TraceEqTraceRestrictOfRangeLe.lean#L12-L22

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.trace_eq_trace_restrict_of_range_le (f : Y →ₗ[ℂ] Y) (Y0 : Submodule ℂ Y)
    (h : LinearMap.range f ≤ Y0) :
    LinearMap.trace ℂ Y f =
      LinearMap.trace ℂ Y0 (f.restrict (fun x _ => h (LinearMap.mem_range_self f x))) := by sorry
