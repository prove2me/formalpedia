-- Prove2me | Theorems.hex_22.hex_7b.Thm_GroundTheory_Automorphic_Reduction_coe_expDiag
-- name    : GroundTheory.Automorphic.Reduction.coe_expDiag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:50:42.66722+00:00
-- url     : https://prove2.me/theorems/227b96a5-c654-53d6-9cbd-4f7a52a3b175
-- title:
--   Reduction: coe exp Diag
-- statement:
--   The Reduction construction uses the coe exp Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L34-L36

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

theorem GroundTheory.Automorphic.Reduction.coe_expDiag (x : Fin (m + 1) → ℝ) :
    ((expDiag 𝕜 m x : diagPosSubgroup (Fin (m + 1)) 𝕜) : GL (Fin (m + 1)) 𝕜) =
      diagPosOf ⟨fun i => Real.exp (x i), fun i => Real.exp_pos _⟩ := by sorry
