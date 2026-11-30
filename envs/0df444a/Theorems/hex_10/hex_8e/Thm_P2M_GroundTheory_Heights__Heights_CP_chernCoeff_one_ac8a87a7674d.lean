-- Prove2me | Theorems.hex_10.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_CP_chernCoeff_one_ac8a87a7674d
-- name    : P2M_GroundTheory_Heights__Heights_CP_chernCoeff_one_ac8a87a7674d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:20:39.877051+00:00
-- url     : https://prove2.me/theorems/108e31f5-00bb-5ee0-9cf2-69f7b64543af
-- title:
--   P2 M Ground Theory Heights  Heights CP chern Coeff one ac8a87a7674d: P2 M Ground Theory Heights  Heights CP chern Coeff one ac8a87a7674d
-- statement:
--   The P2 M Ground Theory Heights  Heights CP chern Coeff one ac8a87a7674d construction uses the P2 M Ground Theory Heights  Heights CP chern Coeff one ac8a87a7674d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L285-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L285-L294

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

theorem P2M_GroundTheory_Heights__Heights_CP_chernCoeff_one_ac8a87a7674d (z : Fin 1 → ℂ) :
    chernCoeff (N := 1) 0 z 0 0 = ((1 / (2 * Real.pi * (1 + ‖z 0‖ ^ 2) ^ 2) : ℝ) : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«chernCoeff_one» := P2M_GroundTheory_Heights__Heights_CP_chernCoeff_one_ac8a87a7674d
