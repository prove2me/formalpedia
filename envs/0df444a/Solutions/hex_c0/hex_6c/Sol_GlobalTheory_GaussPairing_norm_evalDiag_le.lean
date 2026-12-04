-- Prove2me | solution 1 for GlobalTheory.GaussPairing.norm_evalDiag_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:33:39.416744+00:00
-- url     : https://prove2.me/submissions/0dba0293-2766-465f-8fba-7a63571f24ed

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.GaussPairing
open Metric Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
namespace GlobalTheory.GaussPairing
theorem _root_.solution (x : V) : ‖evalDiag x‖ ≤ ‖x‖ * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (fun B => (B.le_opNorm₂ x x).trans_eq (by ring))
end GlobalTheory.GaussPairing
