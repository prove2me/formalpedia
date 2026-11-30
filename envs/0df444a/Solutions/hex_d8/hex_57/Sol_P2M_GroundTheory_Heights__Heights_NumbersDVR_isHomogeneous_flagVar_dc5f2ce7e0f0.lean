-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_isHomogeneous_flagVar_dc5f2ce7e0f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:41:53.206649+00:00
-- url     : https://prove2.me/submissions/e29f51f7-3193-4fdb-9a28-fdac7ae83079

import Mathlib
import Definitions.hex_09.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosure
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_a8.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (N n k : ℕ) : (flagVar N n k).IsHomogeneous 1 := by
  unfold flagVar
  split_ifs
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_zero _ _ _
end GroundTheory.Heights₂.Heights.NumbersDVR
