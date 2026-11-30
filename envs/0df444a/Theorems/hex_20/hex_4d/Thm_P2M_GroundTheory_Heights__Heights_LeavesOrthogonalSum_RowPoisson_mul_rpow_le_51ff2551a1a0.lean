-- Prove2me | Theorems.hex_20.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_mul_rpow_le_51ff2551a1a0
-- name    : P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_mul_rpow_le_51ff2551a1a0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:34:34.682414+00:00
-- url     : https://prove2.me/theorems/204d251c-d2a6-50f1-ac0e-6bf4f8b0ec69
-- title:
--   P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson mul rpow le 51ff2551a1a0: P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson mul rpow le 51ff2551a1a0
-- statement:
--   The P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson mul rpow le 51ff2551a1a0 construction uses the P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson mul rpow le 51ff2551a1a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EisensteinTails/PRowPoisson.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EisensteinTails/PRowPoisson.lean#L36-L42

import Mathlib
import Definitions.hex_53.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_Statements
import Definitions.hex_d6.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_PRowPoisson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LeavesOrthogonalSum
open Complex MeasureTheory Filter Asymptotics
open scoped Real FourierTransform
noncomputable section
open GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson

theorem P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_mul_rpow_le_51ff2551a1a0 {B x r c : ℝ} (hB : 0 < B) (hxB : x ≤ B ^ c) :
    x * B ^ (-(r + c)) ≤ B ^ (-r) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LeavesOrthogonalSum».«RowPoisson».«mul_rpow_le» := P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_mul_rpow_le_51ff2551a1a0
