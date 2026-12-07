-- Prove2me | solution 3 for BookProof.ChapterAttentionLowRank.scoreMatrix_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:07:24.316516+00:00
-- url     : https://prove2.me/submissions/c709f8c1-6765-4b9b-958b-73a336ec1c3f

-- Generated from ChapterAttentionLowRank.lean — theorem BookProof.ChapterAttentionLowRank.scoreMatrix_eq_mul
import Mathlib
import Definitions.hex_74.hex_45.Def_ChapterAttentionLowRank
open BookProof.ChapterAttentionLowRank


open scoped BigOperators

noncomputable section


variable {m d : ℕ}
theorem solution (Q K : Fin m → Fin d → ℝ) :
    scoreMatrix Q K = (Matrix.of Q) * (Matrix.of K).transpose := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
