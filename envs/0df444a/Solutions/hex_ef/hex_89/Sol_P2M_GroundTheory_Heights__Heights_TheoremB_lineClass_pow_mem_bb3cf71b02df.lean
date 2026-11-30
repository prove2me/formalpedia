-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_lineClass_pow_mem_bb3cf71b02df
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:52:44.553434+00:00
-- url     : https://prove2.me/submissions/0932e393-1ec1-444d-8090-a156d68891d3

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_08.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShTotIndependent
import Theorems.hex_70.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_lineClass_isHomogeneous_d9e69ecdc67f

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
variable (d : IndexData)
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (u : Idx d → ℚ) : lineClass d u ^ (d.D + 1) ∈ topSpace d := by
  rw [mem_homogeneousSubmodule]
  simpa using (lineClass_isHomogeneous d u).pow (d.D + 1)
end GroundTheory.Heights₂.Heights.TheoremB
