-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.integrable_of_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:49:31.102174+00:00
-- url     : https://prove2.me/submissions/13a9a3c6-0bef-480b-bf81-305fe6f5dfdf

import Definitions.hex_eb.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LayerLeGeneratedTensorFock
import Definitions.hex_a9.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TotalDegreeBindLeOfLinear
import Definitions.hex_7c.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TraceIntegralRestrict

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
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {F : Type*} [NormedAddCommGroup F] [SecondCountableTopologyEither Kg F]
    {f : Kg → F} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
end ReciprocityTheory.ChartRestriction.DS.TRGap
