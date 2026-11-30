-- Prove2me | Theorems.hex_04.hex_11.Thm_P2M_GroundTheory_Heights__Heights_SliceIdeal_exists_homogeneous_sub_mem_257639634c84
-- name    : P2M_GroundTheory_Heights__Heights_SliceIdeal_exists_homogeneous_sub_mem_257639634c84
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:20:12.042292+00:00
-- url     : https://prove2.me/theorems/04118437-d461-52b6-a190-e207a2f23378
-- title:
--   P2 M Ground Theory Heights  Heights Slice Ideal exists homogeneous sub mem 257639634c84: P2 M Ground Theory Heights  Heights Slice Ideal exists homogeneous sub mem 257639634c84
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Ideal exists homogeneous sub mem 257639634c84 construction uses the P2 M Ground Theory Heights  Heights Slice Ideal exists homogeneous sub mem 257639634c84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceIdeal.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceIdeal.lean#L16-L37

import Mathlib
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_7b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_MeasurableOfContinuousOnNeZero
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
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
open scoped nonZeroDivisors
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_SliceIdeal_exists_homogeneous_sub_mem_257639634c84 {n : ℕ} (ℓ : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) :
    ∃ d, ∃ G : MvPolynomial (Fin n) ℂ, G.IsHomogeneous d ∧ G - f ∈ Ideal.span {linForm ℓ - 1} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceIdeal».«exists_homogeneous_sub_mem» := P2M_GroundTheory_Heights__Heights_SliceIdeal_exists_homogeneous_sub_mem_257639634c84
