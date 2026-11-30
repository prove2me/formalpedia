-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Taut_contDiff_cutoffN_029118ba8e4f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:19:58.874924+00:00
-- url     : https://prove2.me/submissions/0abecbe4-306f-47cc-a071-203150c486a4

import Mathlib
import Definitions.hex_b9.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_OscWeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.Taut
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.Taut
theorem _root_.solution : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun u : ℂ => cutoff (‖u‖ ^ 2) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  exact h1.comp ((contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))))
end GroundTheory.Heights₂.Heights.LowerBoundFree.Taut
