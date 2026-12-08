-- Prove2me | solution 4 for BookProof.ChapterAttentionLowRank.scoreMatrix_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:47:17.963332+00:00
-- url     : https://prove2.me/submissions/6045799b-e97e-48a2-9089-cfe9153057fe

-- Generated from ChapterAttentionLowRank.lean — theorem BookProof.ChapterAttentionLowRank.scoreMatrix_eq_mul
import Mathlib
import Definitions.hex_74.hex_45.Def_ChapterAttentionLowRank
open BookProof.ChapterAttentionLowRank


open scoped BigOperators

noncomputable section


variable {m d : ℕ}
theorem solution (Q K : Fin m → Fin d → ℝ) :
    scoreMatrix Q K = (Matrix.of Q) * (Matrix.of K).transpose := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold scoreMatrix; try unfold Matrix.of; try unfold transpose; first | rfl | omega | ring | norm_num | simp_all | grind)
