-- Prove2me | Theorems.hex_0b.hex_91.Thm_P2M_GroundTheory_Heights__Heights_FSInv_insertNth_smul_chartVec_158eb3c05f2b
-- name    : P2M_GroundTheory_Heights__Heights_FSInv_insertNth_smul_chartVec_158eb3c05f2b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:53:54.944161+00:00
-- url     : https://prove2.me/theorems/0b910a51-1fce-5457-be4b-bab7a721847e
-- title:
--   P2 M Ground Theory Heights  Heights FSInv insert Nth smul chart Vec 158eb3c05f2b: P2 M Ground Theory Heights  Heights FSInv insert Nth smul chart Vec 158eb3c05f2b
-- statement:
--   The P2 M Ground Theory Heights  Heights FSInv insert Nth smul chart Vec 158eb3c05f2b construction uses the P2 M Ground Theory Heights  Heights FSInv insert Nth smul chart Vec 158eb3c05f2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyInvariance/PAmbChart.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyInvariance/PAmbChart.lean#L29-L34

import Mathlib
import Definitions.hex_f2.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Statements
import Definitions.hex_19.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PAmbChart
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
open scoped LinearAlgebra.Projectivization ENNReal
open MeasureTheory Set
noncomputable section
open GroundTheory.Heights₂.Heights.FSInv
open CP
variable {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_FSInv_insertNth_smul_chartVec_158eb3c05f2b (i : Fin (N + 1)) (t : ℂ) (z : Fin N → ℂ) :
    Fin.insertNth i t (t • z) = t • chartVec i z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FSInv».«insertNth_smul_chartVec» := P2M_GroundTheory_Heights__Heights_FSInv_insertNth_smul_chartVec_158eb3c05f2b
