-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.ms_triPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:59:57.986626+00:00
-- url     : https://prove2.me/submissions/bd164549-d8c1-4076-a5c7-afa33ba67ebd

import Definitions.hex_a8.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriHaar
import Definitions.hex_92.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriUniq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
open ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
namespace ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
theorem _root_.solution : MeasurableSet (triPos N) := isOpen_triPos.measurableSet
end ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
