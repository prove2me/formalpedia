-- Prove2me | Theorems.hex_11.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_CP_restrictForm_coordForm_ne_zero_cff61d95717f
-- name    : P2M_GroundTheory_Heights__Heights_CP_restrictForm_coordForm_ne_zero_cff61d95717f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:20:59.598328+00:00
-- url     : https://prove2.me/theorems/11efe491-145d-4850-8b81-3050abebc306
-- title:
--   P2 M Ground Theory Heights  Heights CP restrict Form coord Form ne zero cff61d95717f: P2 M Ground Theory Heights  Heights CP restrict Form coord Form ne zero cff61d95717f
-- statement:
--   The P2 M Ground Theory Heights  Heights CP restrict Form coord Form ne zero cff61d95717f construction uses the P2 M Ground Theory Heights  Heights CP restrict Form coord Form ne zero cff61d95717f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L105-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyMetric.lean#L105-L114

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

theorem P2M_GroundTheory_Heights__Heights_CP_restrictForm_coordForm_ne_zero_cff61d95717f (i : Fin (N + 1)) {x : CP N} (hx : x ∈ chartDomain i) :
    restrictForm (coordForm i) x ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«restrictForm_coordForm_ne_zero» := P2M_GroundTheory_Heights__Heights_CP_restrictForm_coordForm_ne_zero_cff61d95717f
