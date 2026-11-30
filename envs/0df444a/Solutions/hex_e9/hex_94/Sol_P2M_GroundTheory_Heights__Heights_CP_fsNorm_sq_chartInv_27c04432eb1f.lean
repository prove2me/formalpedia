-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_fsNorm_sq_chartInv_27c04432eb1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:06:06.601647+00:00
-- url     : https://prove2.me/submissions/02c82b37-3e2c-44d0-a4ac-ed30c190ddf6

import Mathlib
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Theorems.hex_d6.hex_56.Thm_P2M_GroundTheory_Heights__Heights_euclideanNorm_sq_ee20e7338b48
import Theorems.hex_e5.hex_59.Thm_P2M_GroundTheory_Heights__Heights_CP_normSq2_chartVec_68666587fbed
import Theorems.hex_43.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNorm_restrictForm_mk_6f39a1786965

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
open Topology Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution (ℓ : (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ) (i : Fin (N + 1)) (z : Fin N → ℂ) :
    fsNorm (chartInv i z) (restrictForm ℓ _) ^ 2 = ‖ℓ (chartVec i z)‖ ^ 2 / (1 + ∑ j, ‖z j‖ ^ 2) := by
  rw [chartInv, fsNorm_restrictForm_mk, div_pow, euclideanNorm_sq, normSq2_chartVec]
end GroundTheory.Heights₂.Heights.CP
