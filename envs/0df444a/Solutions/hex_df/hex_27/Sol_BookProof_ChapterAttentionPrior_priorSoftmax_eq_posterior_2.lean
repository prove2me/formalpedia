-- Prove2me | solution 2 for BookProof.ChapterAttentionPrior.priorSoftmax_eq_posterior
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:37:25.317487+00:00
-- url     : https://prove2.me/submissions/ecaf893f-9f45-483c-8e01-e1ed68374dde

-- Generated from ChapterAttentionPrior.lean — theorem BookProof.ChapterAttentionPrior.priorSoftmax_eq_posterior
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Mathlib
import Definitions.hex_b6.hex_fb.Def_ChapterAttentionPrior
import Definitions.hex_54.hex_63.Def_ChapterBayesInference
open BookProof.ChapterBayesInference
open BookProof.ChapterAttentionPrior


open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m : ℕ}
theorem solution (w : Fin m → ℝ) (beta : ℝ) (s : Fin m → ℝ) (j : Fin m) :
    priorSoftmax w beta s j
      = posterior w (fun l (_ : Unit) => Real.exp (beta * s l)) () j := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
