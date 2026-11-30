-- Prove2me | solution 1 for MultiProjectiveCoordinates.isFormOff_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:38:23.900631+00:00
-- url     : https://prove2.me/submissions/47e2d5ff-79fb-4dab-81fb-61d71cc7eeab

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_24.hex_91.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_AevalCoordProd
import Definitions.hex_dc.hex_a7.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_IsFormOffMul
import Theorems.hex_c3.hex_8a.Thm_MultiProjectiveCoordinates_Val_mh_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology
namespace MultiProjectiveCoordinates
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (d : ℕ) (u v : MRing ι), IsArithVar (mCoordIdeal y) d → IsFormOff (mCoordIdeal y) u → IsFormOff (mCoordIdeal y) v → IsFormOff (mCoordIdeal y) (u * v) := by
  intro K _ ι _ Ω _ y d u v hA hu hv
  obtain ⟨⟨a, ha⟩, hu⟩ := hu
  obtain ⟨⟨b, hb⟩, hv⟩ := hv
  refine ⟨⟨_, MultiProjectiveCoordinates.Val.mh_mul ha hb⟩, fun h => ?_⟩
  exact (hA.2.1.1.mem_or_mem h).elim hu hv
end MultiProjectiveCoordinates
