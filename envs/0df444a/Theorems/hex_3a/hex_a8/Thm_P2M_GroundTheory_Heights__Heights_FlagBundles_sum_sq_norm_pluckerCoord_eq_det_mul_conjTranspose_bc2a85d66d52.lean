-- Prove2me | Theorems.hex_3a.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_sum_sq_norm_pluckerCoord_eq_det_mul_conjTranspose_bc2a85d66d52
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_sum_sq_norm_pluckerCoord_eq_det_mul_conjTranspose_bc2a85d66d52
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:42:19.74785+00:00
-- url     : https://prove2.me/theorems/3aa8a0a7-299e-4dea-b173-f8bc542c5981
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles sum sq norm plucker Coord eq det mul conj Transpose bc2a85d66d52: P2 M Ground Theory Heights  Heights Flag Bundles sum sq norm plucker Coord eq det mul
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles sum sq norm plucker Coord eq det mul conj Transpose bc2a85d66d52 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles sum sq norm plucker Coord eq det mul conj Transpose bc2a85d66d52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGramSumOfMinors.lean#L23-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGramSumOfMinors.lean#L23-L64

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_1e.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGramSumOfMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open Finset
open scoped ComplexConjugate Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_sum_sq_norm_pluckerCoord_eq_det_mul_conjTranspose_bc2a85d66d52 (h0 : PluckerFrameChange.Statement)
    {l N : ℕ} (V : Matrix (Fin l) (Fin N) ℂ) :
    (((∑ I ∈ powersetCard l (univ : Finset (Fin N)), ‖pluckerCoord V I‖ ^ 2 : ℝ)) : ℂ) =
      (V * Vᴴ).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«sum_sq_norm_pluckerCoord_eq_det_mul_conjTranspose» := P2M_GroundTheory_Heights__Heights_FlagBundles_sum_sq_norm_pluckerCoord_eq_det_mul_conjTranspose_bc2a85d66d52
