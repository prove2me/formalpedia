-- Prove2me | Theorems.hex_3d.hex_96.Thm_MarkovScattering_GraphMomentum_Polygon_bubbleMomentumDifference_resolvent
-- name    : MarkovScattering.GraphMomentum.Polygon.bubbleMomentumDifference_resolvent
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:25:08.581145+00:00
-- url     : https://prove2.me/theorems/3d96ca89-7ccf-56ff-9e8a-a7da3a7bb1f0
-- title:
--   Resolvent identity for momentum subtraction of a scalar bubble
-- statement:
--   For the second line mass b>0, the momentum-subtracted bubble integrand equals minus (2 k·p+|p|²) times the three propagators with arguments k, k+p and k, respectively.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/GraphMomentumBubbleMomentumSubtraction.lean#L22-L40

import Definitions.hex_db.hex_1b.Def_MarkovScattering_MomentumSubtractedBubble

set_option autoImplicit false
open MeasureTheory MarkovScattering.GraphMomentum.Polygon
open scoped BigOperators
noncomputable section

theorem MarkovScattering.GraphMomentum.Polygon.bubbleMomentumDifference_resolvent {b : ℝ} (hb : 0 < b)
    (a : ℝ) (p k : Fin 4 → ℝ) :
    bubbleMomentumDifference a b p k =
      -bubbleShiftNumerator p k * (ordinaryBubblePropagator a k * ordinaryBubblePropagator b (k+p) * ordinaryBubblePropagator b k) := by sorry
