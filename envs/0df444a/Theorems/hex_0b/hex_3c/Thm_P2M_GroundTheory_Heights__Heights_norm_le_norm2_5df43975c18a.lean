-- Prove2me | Theorems.hex_0b.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_norm_le_norm2_5df43975c18a
-- name    : P2M_GroundTheory_Heights__Heights_norm_le_norm2_5df43975c18a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:38.484627+00:00
-- url     : https://prove2.me/theorems/0b3c6393-8069-5b80-830a-447865c90a96
-- title:
--   P2 M Ground Theory Heights  Heights norm le norm2 5df43975c18a: P2 M Ground Theory Heights  Heights norm le norm2 5df43975c18a
-- statement:
--   The P2 M Ground Theory Heights  Heights norm le norm2 5df43975c18a construction uses the P2 M Ground Theory Heights  Heights norm le norm2 5df43975c18a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L40-L43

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

theorem P2M_GroundTheory_Heights__Heights_norm_le_norm2_5df43975c18a (v : ι → ℂ) (i : ι) : ‖v i‖ ≤ norm2 v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«norm_le_norm2» := P2M_GroundTheory_Heights__Heights_norm_le_norm2_5df43975c18a
