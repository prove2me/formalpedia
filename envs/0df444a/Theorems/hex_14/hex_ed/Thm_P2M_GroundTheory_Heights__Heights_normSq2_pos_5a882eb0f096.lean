-- Prove2me | Theorems.hex_14.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_normSq2_pos_5a882eb0f096
-- name    : P2M_GroundTheory_Heights__Heights_normSq2_pos_5a882eb0f096
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:14:41.418521+00:00
-- url     : https://prove2.me/theorems/14edf137-fe9f-5e90-972b-4a7f548b25ea
-- title:
--   P2 M Ground Theory Heights  Heights norm Sq2 pos 5a882eb0f096: P2 M Ground Theory Heights  Heights norm Sq2 pos 5a882eb0f096
-- statement:
--   The P2 M Ground Theory Heights  Heights norm Sq2 pos 5a882eb0f096 construction uses the P2 M Ground Theory Heights  Heights norm Sq2 pos 5a882eb0f096 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L25-L28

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

theorem P2M_GroundTheory_Heights__Heights_normSq2_pos_5a882eb0f096 {v : ι → ℂ} (hv : v ≠ 0) : 0 < normSq2 v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«normSq2_pos» := P2M_GroundTheory_Heights__Heights_normSq2_pos_5a882eb0f096
