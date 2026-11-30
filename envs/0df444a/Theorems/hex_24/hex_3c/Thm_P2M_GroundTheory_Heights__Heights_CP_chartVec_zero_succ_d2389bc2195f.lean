-- Prove2me | Theorems.hex_24.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_CP_chartVec_zero_succ_d2389bc2195f
-- name    : P2M_GroundTheory_Heights__Heights_CP_chartVec_zero_succ_d2389bc2195f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:59.222112+00:00
-- url     : https://prove2.me/theorems/243c4d9d-19d4-52cc-ae10-2741a7eb5800
-- title:
--   P2 M Ground Theory Heights  Heights CP chart Vec zero succ d2389bc2195f: P2 M Ground Theory Heights  Heights CP chart Vec zero succ d2389bc2195f
-- statement:
--   The P2 M Ground Theory Heights  Heights CP chart Vec zero succ d2389bc2195f construction uses the P2 M Ground Theory Heights  Heights CP chart Vec zero succ d2389bc2195f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L220-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L220-L221

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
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
open MeasureTheory Topology Set MvPolynomial
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_chartVec_zero_succ_d2389bc2195f (z : Fin N → ℂ) (j : Fin N) : chartVec 0 z j.succ = z j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«chartVec_zero_succ» := P2M_GroundTheory_Heights__Heights_CP_chartVec_zero_succ_d2389bc2195f
