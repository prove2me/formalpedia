-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_euclideanNorm_sq_ee20e7338b48
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:59:58.37259+00:00
-- url     : https://prove2.me/submissions/a8790952-2c0b-4230-bc70-8d14016c69d4

import Mathlib
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Theorems.hex_23.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_normSq2_nonneg_ca6952b7b9b3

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
variable {ι : Type*} [Fintype ι]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (v : ι → ℂ) : norm2 v ^ 2 = normSq2 v := Real.sq_sqrt (normSq2_nonneg v)
end GroundTheory.Heights₂.Heights
