-- Prove2me | Theorems.hex_2a.hex_a4.Thm_GroundTheory_Automorphic_Reduction_measure_localSiegel_lt_top
-- name    : GroundTheory.Automorphic.Reduction.measure_localSiegel_lt_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:01:23.460138+00:00
-- url     : https://prove2.me/theorems/2aa43f1f-8d07-53c6-876f-0c8d4170779d
-- title:
--   Reduction: measure local Siegel lt top
-- statement:
--   The Reduction construction uses the measure local Siegel lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolume.lean#L141-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolume.lean#L141-L196

import Mathlib
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_c1.hex_09.Def_GroundTheory_AutomorphicForms_RestrictedProductMatrix
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Set Matrix NumberField
open scoped NNReal ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
open GroundTheory.Global
variable {K : Type*} [Field K]

theorem GroundTheory.Automorphic.Reduction.measure_localSiegel_lt_top (w : InfinitePlace K) {n : ℕ}
    [MeasurableSpace (GL (Fin n) w.Completion)] [BorelSpace (GL (Fin n) w.Completion)]
    (μ : Measure (GL (Fin n) w.Completion)) [μ.IsHaarMeasure] {ω : Set (GL (Fin n) w.Completion)}
    (hω : IsCompact ω) (hωB : ∀ b ∈ ω, (b : Matrix (Fin n) (Fin n) w.Completion).IsUpperTriangular)
    {t c₁ c₂ : ℝ} (ht : 0 < t) (hc₁ : 0 < c₁) : μ (localSiegel w ω t c₁ c₂) < ⊤ := by sorry
