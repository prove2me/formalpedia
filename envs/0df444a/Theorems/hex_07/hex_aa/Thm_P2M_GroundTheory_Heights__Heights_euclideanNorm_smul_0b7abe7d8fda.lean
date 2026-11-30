-- Prove2me | Theorems.hex_07.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_euclideanNorm_smul_0b7abe7d8fda
-- name    : P2M_GroundTheory_Heights__Heights_euclideanNorm_smul_0b7abe7d8fda
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:41:37.450524+00:00
-- url     : https://prove2.me/theorems/07aa08ba-96da-44d3-a021-42cf2c48e813
-- title:
--   P2 M Ground Theory Heights  Heights euclidean Norm smul 0b7abe7d8fda: P2 M Ground Theory Heights  Heights euclidean Norm smul 0b7abe7d8fda
-- statement:
--   The P2 M Ground Theory Heights  Heights euclidean Norm smul 0b7abe7d8fda construction uses the P2 M Ground Theory Heights  Heights euclidean Norm smul 0b7abe7d8fda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L37-L38

import Mathlib
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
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

theorem P2M_GroundTheory_Heights__Heights_euclideanNorm_smul_0b7abe7d8fda (t : ℂ) (v : ι → ℂ) : norm2 (t • v) = ‖t‖ * norm2 v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«euclideanNorm_smul» := P2M_GroundTheory_Heights__Heights_euclideanNorm_smul_0b7abe7d8fda
