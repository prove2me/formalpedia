-- Prove2me | Theorems.hex_2c.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_norm_fourier_le_03e0a600857c
-- name    : P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_norm_fourier_le_03e0a600857c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:34:35.689083+00:00
-- url     : https://prove2.me/theorems/2c1c4773-b8e8-57f1-8a6f-6991e317e4a2
-- title:
--   P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson norm fourier le 03e0a600857c: P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson norm fourier le 03e0a600857c
-- statement:
--   The P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson norm fourier le 03e0a600857c construction uses the P2 M Ground Theory Heights  Heights Leaves Orthogonal Sum Row Poisson norm fourier le 03e0a600857c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EisensteinTails/PRowPoisson.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EisensteinTails/PRowPoisson.lean#L61-L66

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

theorem P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_norm_fourier_le_03e0a600857c {f : ℝ → ℂ} (w : ℝ) : ‖𝓕 f w‖ ≤ ∫ v, ‖f v‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LeavesOrthogonalSum».«RowPoisson».«norm_fourier_le» := P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_norm_fourier_le_03e0a600857c
