-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Taut_contDiffAt_oscW_54f405c55a36
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:26:41.922867+00:00
-- url     : https://prove2.me/submissions/951cedff-b9fd-4066-b2ab-3c34354fc1ef

import Mathlib
import Definitions.hex_b9.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_OscWeight
import Theorems.hex_d7.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Taut_contDiff_cutoffN_029118ba8e4f
import Theorems.hex_72.hex_07.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Taut_contDiffAt_oscS_4ee900e42b72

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
theorem _root_.solution {u : ℂ} (hu : u ≠ 0) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) oscW u :=
  contDiff_cutoffN.contDiffAt.mul (contDiffAt_oscS hu)
end GroundTheory.Heights₂.Heights.LowerBoundFree.Taut
