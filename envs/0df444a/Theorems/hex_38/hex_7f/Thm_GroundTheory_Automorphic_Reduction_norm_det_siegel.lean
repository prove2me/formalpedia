-- Prove2me | Theorems.hex_38.hex_7f.Thm_GroundTheory_Automorphic_Reduction_norm_det_siegel
-- name    : GroundTheory.Automorphic.Reduction.norm_det_siegel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:29.860248+00:00
-- url     : https://prove2.me/theorems/387f15c3-b75d-56d2-b0b6-1be6f7eab59f
-- title:
--   Reduction: norm det siegel
-- statement:
--   The Reduction construction uses the norm det siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L203-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L203-L212

import Mathlib
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Set Matrix
open scoped NNReal ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]

theorem GroundTheory.Automorphic.Reduction.norm_det_siegel {n : ℕ} {b : GL (Fin n) 𝕜}
    (hb : (b : Matrix (Fin n) (Fin n) 𝕜).IsUpperTriangular) (r : PosDiag (Fin n))
    (k : unitaryGroup (Fin n) 𝕜) :
    ‖((b * diagPosOf r * Unitary.toUnits k : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜).det‖ =
      ∏ i, (‖(b : Matrix (Fin n) (Fin n) 𝕜) i i‖ * r.1 i) := by sorry
