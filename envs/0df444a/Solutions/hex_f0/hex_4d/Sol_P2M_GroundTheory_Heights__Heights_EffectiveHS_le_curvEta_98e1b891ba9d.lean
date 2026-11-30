-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_le_curvEta_98e1b891ba9d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:24:08.057267+00:00
-- url     : https://prove2.me/submissions/9e027834-c1e1-4863-9375-c56e4ac84e7c

import Mathlib
import Definitions.hex_30.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PCurvature

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Real
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution {x : ℝ} (hx : 1 ≤ x) : x ≤ curvEta x := by
  have := log_nonneg hx
  unfold curvEta
  linarith
end GroundTheory.Heights₂.Heights.EffectiveHS
