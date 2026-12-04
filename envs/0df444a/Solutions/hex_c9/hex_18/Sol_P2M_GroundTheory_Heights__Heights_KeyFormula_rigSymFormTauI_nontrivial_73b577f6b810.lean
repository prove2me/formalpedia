-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_rigSymFormTauI_nontrivial_73b577f6b810
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:27:35.605915+00:00
-- url     : https://prove2.me/submissions/1f37ad9f-76a7-4cdd-b27c-4852275bb9d3

import Mathlib
import Definitions.hex_a5.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ThetaKeyFormula_RigSymFormTauINontrivial
import Theorems.hex_95.hex_93.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_thetaOneVar_mem_8757e676fc2f
import Theorems.hex_8b.hex_20.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_thetaOneVar_ne_zero_a962d06be8ea

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix Real
noncomputable section
namespace GroundTheory.Heights₂.Heights.KeyFormula
theorem _root_.solution :
    rigSymFormTauI.g = 1 ∧ ∃ f ∈ rigSymFormTauI.S 1, f ≠ 0 :=
  ⟨rfl, thetaOneVar, thetaOneVar_mem, thetaOneVar_ne_zero⟩
end GroundTheory.Heights₂.Heights.KeyFormula
