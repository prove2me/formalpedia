-- Prove2me | Theorems.hex_33.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_str_eq_str_ker
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.str_eq_str_ker
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:14.29066+00:00
-- url     : https://prove2.me/theorems/334c2858-6c69-5240-a039-6d80d50e72a1
-- title:
--   TRGap: str eq str ker
-- statement:
--   The TRGap construction uses the str eq str ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TraceEqTraceRestrictOfRangeLe.lean#L49-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TraceEqTraceRestrictOfRangeLe.lean#L49-L99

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
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.str_eq_str_ker (Dl Γ B : Y →ₗ[ℂ] Y) (hD : ∀ x y, inner ℂ (Dl x) y = inner ℂ x (Dl y))
    (hΓD : ∀ x, Γ (Dl x) = -Dl (Γ x)) (hBD : ∀ x, B (Dl x) = Dl (B x)) :
    ∃ hk : ∀ x ∈ LinearMap.ker Dl, (Γ ∘ₗ B) x ∈ LinearMap.ker Dl,
      LinearMap.trace ℂ Y (Γ ∘ₗ B) = LinearMap.trace ℂ (LinearMap.ker Dl) ((Γ ∘ₗ B).restrict hk) := by sorry
