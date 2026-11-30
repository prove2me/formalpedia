-- Prove2me | Theorems.hex_00.hex_c7.Thm_GroundTheory_Automorphic_Reduction_isHaarMeasure_map_expDiag
-- name    : GroundTheory.Automorphic.Reduction.isHaarMeasure_map_expDiag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:51:06.709652+00:00
-- url     : https://prove2.me/theorems/00c750a0-7892-5a42-8fa9-69deda27d73f
-- title:
--   Reduction: is Haar Measure map exp Diag
-- statement:
--   The Reduction construction uses the is Haar Measure map exp Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L47-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L47-L67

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

theorem GroundTheory.Automorphic.Reduction.isHaarMeasure_map_expDiag :
    (Measure.map (expDiag 𝕜 m) (volume : Measure (Fin (m + 1) → ℝ))).IsHaarMeasure := by sorry
