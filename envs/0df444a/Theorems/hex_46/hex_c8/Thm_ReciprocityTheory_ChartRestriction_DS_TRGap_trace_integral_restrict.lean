-- Prove2me | Theorems.hex_46.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_trace_integral_restrict
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.trace_integral_restrict
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:48:43.275357+00:00
-- url     : https://prove2.me/theorems/46c898fc-9ddc-5bb1-aefa-655ece00155b
-- title:
--   TRGap: trace integral restrict
-- statement:
--   The TRGap construction uses the trace integral restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TraceIntegralRestrict.lean#L22-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TraceIntegralRestrict.lean#L22-L46

import Definitions.hex_eb.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LayerLeGeneratedTensorFock
import Definitions.hex_a9.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TotalDegreeBindLeOfLinear
import Definitions.hex_7c.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TraceIntegralRestrict
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {Kg : Type*} [TopologicalSpace Kg] [CompactSpace Kg] [MeasurableSpace Kg] [BorelSpace Kg]
  {μ : Measure Kg} [IsFiniteMeasure μ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopologyEither Kg H]

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.trace_integral_restrict (L : Submodule ℂ H) [FiniteDimensional ℂ L] {c : Kg → ℂ} (hc : Continuous c)
    (A : Kg → (H →L[ℂ] H)) (hA : ∀ v, Continuous fun k => A k v) (hAL : ∀ k, ∀ x ∈ L, A k x ∈ L)
    (B : H →L[ℂ] H) (hB : ∀ w, B w = ∫ k, c k • A k w ∂μ) (hBL : ∀ x ∈ L, B x ∈ L) :
    LinearMap.trace ℂ L ((B : H →ₗ[ℂ] H).restrict hBL) =
      ∫ k, c k * LinearMap.trace ℂ L ((A k : H →ₗ[ℂ] H).restrict (hAL k)) ∂μ := by sorry
