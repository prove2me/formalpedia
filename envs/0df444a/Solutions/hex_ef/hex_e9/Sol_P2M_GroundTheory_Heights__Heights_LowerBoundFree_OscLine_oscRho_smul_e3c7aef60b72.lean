-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLine_oscRho_smul_e3c7aef60b72
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:19:25.088547+00:00
-- url     : https://prove2.me/submissions/a1af4b64-be33-4ab3-a92c-27043842640c

import Mathlib
import Definitions.hex_b9.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_OscWeight
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_a6.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_OscMuLineObjects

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.OscLine
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.OscLine
theorem _root_.solution (c : Unit → ℂ) (hc : ∀ k, c k ≠ 0) (z : (Σ _ : Unit, Fin 2) → ℂ) :
    oscRho (torusSmul c z) = oscRho z := by
  unfold oscRho torusSmul
  congr 3
  exact mul_div_mul_left _ _ (hc ())
end GroundTheory.Heights₂.Heights.LowerBoundFree.OscLine
