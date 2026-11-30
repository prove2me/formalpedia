-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryRep.ccToL1_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:49:26.486873+00:00
-- url     : https://prove2.me/submissions/ec330672-9c56-4e9d-8feb-9b1343bd2470

import Mathlib
import Definitions.hex_8b.hex_f7.Def_GroundTheory_AutomorphicForms_TraceFormulaCompact
import Definitions.hex_37.hex_33.Def_GroundTheory_AutomorphicForms_CompactFormulaSums

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.UnitaryRep
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
namespace GroundTheory.Automorphic.UnitaryRep
theorem _root_.solution : ccToL1 μ (0 : CompactlySupportedContinuousMap G ℂ) = 0 := by
  unfold ccToL1
  exact MemLp.toLp_zero _
end GroundTheory.Automorphic.UnitaryRep
