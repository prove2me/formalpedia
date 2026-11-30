-- Prove2me | Theorems.hex_23.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_normSq2_nonneg_ca6952b7b9b3
-- name    : P2M_GroundTheory_Heights__Heights_normSq2_nonneg_ca6952b7b9b3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:41:17.690408+00:00
-- url     : https://prove2.me/theorems/239aa970-f021-57be-b6dd-6bb185a1679c
-- title:
--   P2 M Ground Theory Heights  Heights norm Sq2 nonneg ca6952b7b9b3: P2 M Ground Theory Heights  Heights norm Sq2 nonneg ca6952b7b9b3
-- statement:
--   The P2 M Ground Theory Heights  Heights norm Sq2 nonneg ca6952b7b9b3 construction uses the P2 M Ground Theory Heights  Heights norm Sq2 nonneg ca6952b7b9b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L22-L23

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

theorem P2M_GroundTheory_Heights__Heights_normSq2_nonneg_ca6952b7b9b3 (v : ι → ℂ) : 0 ≤ normSq2 v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«normSq2_nonneg» := P2M_GroundTheory_Heights__Heights_normSq2_nonneg_ca6952b7b9b3
