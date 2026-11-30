-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_exists_mem_bigCellGL2_bcb8b2a54ef3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:58.420358+00:00
-- url     : https://prove2.me/submissions/ae74be48-1ea0-4b22-a2b7-308cae336e73

import Mathlib
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open scoped Pointwise
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution (K : Type*) [Field K] :
    ∃ g : GL (Fin 2) K, g ∈ bigCellGL2 K := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; -1, 0] (by simp [Matrix.det_fin_two]), ?_⟩
  simp [bigCellGL2]
end GroundTheory.Heights₂.Theta
