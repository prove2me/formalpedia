-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.lamM_univ_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:39:35.301169+00:00
-- url     : https://prove2.me/submissions/68ec4dea-9834-4065-b8f9-a0bb73218330

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_90.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensG
import Theorems.hex_e9.hex_27.Thm_Formalism_MainNotions_S_Gauge_lamM_applyG
import Theorems.hex_d5.hex_61.Thm_Formalism_MainNotions_S_Gauge_continuous_chartJac_thetaExp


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
theorem _root_.solution (ε : Fin n → Bool) (s : ℝ) : lamM ε s univ < ∞ := by
  rw [lamM_applyG ε s MeasurableSet.univ, preimage_univ, univ_inter]
  calc ∫⁻ t in Metric.ball (0 : EL ε) s, jd ε t ≤ ∫⁻ t in Metric.closedBall (0 : EL ε) s, jd ε t :=
        lintegral_mono_set Metric.ball_subset_closedBall
    _ = ∫⁻ t in Metric.closedBall (0 : EL ε) s, ((Real.toNNReal (chartJac (thetaExp ε) t) : NNReal) : ℝ≥0∞) := rfl
    _ < ∞ := setLIntegral_lt_top_of_isCompact (measure_closedBall_lt_top).ne (isCompact_closedBall 0 s)
        (continuous_real_toNNReal.comp (continuous_chartJac_thetaExp ε))
end Formalism.MainNotions.S.Gauge
