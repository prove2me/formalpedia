-- Prove2me | Theorems.hex_24.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_SliceDim_homogeneousComponent_zero_linForm_sub_one_0120e722f5e5
-- name    : P2M_GroundTheory_Heights__Heights_SliceDim_homogeneousComponent_zero_linForm_sub_one_0120e722f5e5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:35:54.591348+00:00
-- url     : https://prove2.me/theorems/24ed906e-4c14-5139-8c37-8aa3a9c637b4
-- title:
--   P2 M Ground Theory Heights  Heights Slice Dim homogeneous Component zero lin Form sub one 0120e722f5e5: P2 M Ground Theory Heights  Heights Slice Dim homogeneous Component zero lin Form sub one 0120e7
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Dim homogeneous Component zero lin Form sub one 0120e722f5e5 construction uses the P2 M Ground Theory Heights  Heights Slice Dim homogeneous Component zero lin Form sub one 0120e722f5e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceDim.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceDim.lean#L12-L15

import Mathlib
import Definitions.hex_af.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceDim
import Definitions.hex_7b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_MeasurableOfContinuousOnNeZero
import Definitions.hex_fd.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceDim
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
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_SliceDim_homogeneousComponent_zero_linForm_sub_one_0120e722f5e5 {n : ℕ} (ℓ : Fin n → ℂ) :
    homogeneousComponent 0 (linForm ℓ - 1 : MvPolynomial (Fin n) ℂ) = -1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceDim».«homogeneousComponent_zero_linForm_sub_one» := P2M_GroundTheory_Heights__Heights_SliceDim_homogeneousComponent_zero_linForm_sub_one_0120e722f5e5
