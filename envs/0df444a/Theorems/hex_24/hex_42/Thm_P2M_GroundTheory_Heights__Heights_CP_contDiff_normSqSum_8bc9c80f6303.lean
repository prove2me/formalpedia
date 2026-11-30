-- Prove2me | Theorems.hex_24.hex_42.Thm_P2M_GroundTheory_Heights__Heights_CP_contDiff_normSqSum_8bc9c80f6303
-- name    : P2M_GroundTheory_Heights__Heights_CP_contDiff_normSqSum_8bc9c80f6303
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:12.323214+00:00
-- url     : https://prove2.me/theorems/2442174f-e07d-573c-831b-69f4ba7539f4
-- title:
--   P2 M Ground Theory Heights  Heights CP cont Diff norm Sq Sum 8bc9c80f6303: P2 M Ground Theory Heights  Heights CP cont Diff norm Sq Sum 8bc9c80f6303
-- statement:
--   The P2 M Ground Theory Heights  Heights CP cont Diff norm Sq Sum 8bc9c80f6303 construction uses the P2 M Ground Theory Heights  Heights CP cont Diff norm Sq Sum 8bc9c80f6303 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L125-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L125-L126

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
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_contDiff_normSqSum_8bc9c80f6303 : ContDiff ℝ ∞ (fun z : Fin N → ℂ => ∑ j, ‖z j‖ ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«contDiff_normSqSum» := P2M_GroundTheory_Heights__Heights_CP_contDiff_normSqSum_8bc9c80f6303
