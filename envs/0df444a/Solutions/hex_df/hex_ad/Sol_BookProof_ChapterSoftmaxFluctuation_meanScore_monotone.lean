-- Prove2me | solution 1 for BookProof.ChapterSoftmaxFluctuation.meanScore_monotone
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:29:53.000877+00:00
-- url     : https://prove2.me/submissions/d02eb461-6499-4168-a64c-b4b462e592c2

-- Generated from ChapterSoftmaxFluctuation.lean — solution of BookProof.ChapterSoftmaxFluctuation.meanScore_monotone
import Mathlib
import Definitions.hex_ff.hex_7c.Def_ChapterSoftmaxFluctuation
import Theorems.hex_b8.hex_72.Thm_BookProof_ChapterSoftmaxFluctuation_varScore_nonneg
import Theorems.hex_70.hex_14.Thm_BookProof_ChapterSoftmaxFluctuation_hasDerivAt_meanScore
import Theorems.hex_d0.hex_45.Thm_BookProof_ChapterSoftmaxFluctuation_deriv_meanScore
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
open BookProof.ChapterSoftmaxFluctuation



open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m : ℕ}

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (s : Fin m → ℝ) (i : Fin m) :
    Monotone fun b : ℝ => meanScore b s := by

  have hdiff : Differentiable ℝ fun b : ℝ => meanScore b s := fun b =>
    (hasDerivAt_meanScore b s i).differentiableAt
  refine monotone_of_deriv_nonneg hdiff fun b => ?_
  rw [deriv_meanScore b s i]
  exact varScore_nonneg b s
