-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.GMon.analyticAt_update_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:23:06.744266+00:00
-- url     : https://prove2.me/submissions/f847e0b3-b019-4a93-be55-7d0c3d11f9e7

import Mathlib
import Definitions.hex_1f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRiemannExtensionAnalytic
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open Metric Filter Topology Set
open PositivityTheory.UnitarySelfGeneration.GMon
variable {e : ℕ}
namespace PositivityTheory.UnitarySelfGeneration.GMon
theorem _root_.solution (i : Fin e) (t : ℂ) (z : Fin e → ℂ) :
    AnalyticAt ℂ (fun w : Fin e → ℂ => Function.update w i t) z := by
  refine analyticAt_pi_iff.mpr fun j => ?_
  by_cases h : j = i
  · subst h; simpa using analyticAt_const
  · simp only [Function.update_of_ne h]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin e => ℂ) j).analyticAt z
end PositivityTheory.UnitarySelfGeneration.GMon
