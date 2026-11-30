-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_linearPoly_mem_sections_degree_one_44d6f356f7b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:38:23.969368+00:00
-- url     : https://prove2.me/submissions/921e441e-5855-4362-872e-257a63a2eb68

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ContDiff
open MeasureTheory Topology Set MvPolynomial
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution (ℓ : (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ) : linearPoly ℓ ∈ H0 N 1 := by
  rw [mem_homogeneousSubmodule, linearPoly]
  exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_C _ _).mul (isHomogeneous_X _ i)
end GroundTheory.Heights₂.Heights.CP
