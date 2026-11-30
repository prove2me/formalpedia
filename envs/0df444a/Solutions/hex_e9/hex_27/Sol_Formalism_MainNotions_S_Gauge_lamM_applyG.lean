-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.lamM_applyG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:30:35.863559+00:00
-- url     : https://prove2.me/submissions/f422e821-fac6-4f10-bf9d-481be931f499

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_90.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensG
import Theorems.hex_f4.hex_f4.Thm_Formalism_MainNotions_S_Gauge_measurable_expCG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set Function
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
variable {ε : Fin n → Bool}
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) (s : ℝ) {A : Set (Formalism.REAL.UJ ε)} (hA : MeasurableSet A) :
    lamM ε s A = ∫⁻ t in expC ε ⁻¹' A ∩ Metric.ball 0 s, jd ε t := by
  rw [lamM, Measure.map_apply (measurable_expCG ε) hA, withDensity_apply _ (hA.preimage (measurable_expCG ε)),
    Measure.restrict_restrict (hA.preimage (measurable_expCG ε))]
end Formalism.MainNotions.S.Gauge
