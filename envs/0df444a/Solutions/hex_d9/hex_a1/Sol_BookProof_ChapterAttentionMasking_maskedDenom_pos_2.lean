-- Prove2me | solution 2 for BookProof.ChapterAttentionMasking.maskedDenom_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:13:46.762706+00:00
-- url     : https://prove2.me/submissions/70b6dc0c-88fb-42d7-9ab9-d26eda161337

-- Generated from ChapterAttentionMasking.lean — theorem BookProof.ChapterAttentionMasking.maskedDenom_pos
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Mathlib
import Definitions.hex_59.hex_fc.Def_ChapterAttentionMasking
open BookProof.ChapterAttentionMasking


open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m : ℕ}
theorem solution (beta : ℝ) (s : Fin m → ℝ) {S : Finset (Fin m)} (hS : S.Nonempty) :
    0 < ∑ l ∈ S, Real.exp (beta * s l) := by 
  first | positivity | simp
