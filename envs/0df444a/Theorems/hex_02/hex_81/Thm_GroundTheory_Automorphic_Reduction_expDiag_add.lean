-- Prove2me | Theorems.hex_02.hex_81.Thm_GroundTheory_Automorphic_Reduction_expDiag_add
-- name    : GroundTheory.Automorphic.Reduction.expDiag_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:27.598953+00:00
-- url     : https://prove2.me/theorems/028120ef-7075-5188-9017-d1eb5bf2a243
-- title:
--   Reduction: exp Diag add
-- statement:
--   The Reduction construction uses the exp Diag add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L38-L43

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

theorem GroundTheory.Automorphic.Reduction.expDiag_add (x y : Fin (m + 1) → ℝ) :
    expDiag 𝕜 m (x + y) = expDiag 𝕜 m x * expDiag 𝕜 m y := by sorry
