-- Prove2me | Theorems.hex_33.hex_d7.Thm_P2M_GroundTheory_Heights__Theta_SecondKind_UnitaryRecombination_norm_exp_sub_one_le_bd2115446053
-- name    : P2M_GroundTheory_Heights__Theta_SecondKind_UnitaryRecombination_norm_exp_sub_one_le_bd2115446053
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:02:39.542823+00:00
-- url     : https://prove2.me/theorems/33d7ad26-8e61-417b-ad6b-47703c23a593
-- title:
--   P2 M Ground Theory Heights  Theta Second Kind Unitary Recombination norm exp sub one le bd2115446053: P2 M Ground Theory Heights  Theta Second Kind Unitary Recombination norm exp sub one le bd21154460
-- statement:
--   The P2 M Ground Theory Heights  Theta Second Kind Unitary Recombination norm exp sub one le bd2115446053 construction uses the P2 M Ground Theory Heights  Theta Second Kind Unitary Recombination norm exp sub one le bd2115446053 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/HsInnerSelfEqSumSq.lean#L189-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/HsInnerSelfEqSumSq.lean#L189-L208

import Mathlib
import Definitions.hex_3a.hex_79.Def_GroundTheory_HeightsAndTheta_Theta_LieCoordinates_SecondKindStatements
import Definitions.hex_b7.hex_df.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_HsInnerSelfEqSumSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open Matrix GroundTheory.Automorphic
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Theta.SecondKind
open GroundTheory.Heights₂.Theta.SecondKind.UnitaryRecombination

theorem P2M_GroundTheory_Heights__Theta_SecondKind_UnitaryRecombination_norm_exp_sub_one_le_bd2115446053 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (x : 𝔸) : ‖NormedSpace.exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by sorry

alias «GroundTheory».«Heights₂».«Theta».«SecondKind».«UnitaryRecombination».«norm_exp_sub_one_le» := P2M_GroundTheory_Heights__Theta_SecondKind_UnitaryRecombination_norm_exp_sub_one_le_bd2115446053
