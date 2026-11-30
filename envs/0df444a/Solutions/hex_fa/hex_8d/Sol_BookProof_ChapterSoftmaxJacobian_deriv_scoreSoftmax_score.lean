-- Prove2me | solution 1 for BookProof.ChapterSoftmaxJacobian.deriv_scoreSoftmax_score
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:31:38.838989+00:00
-- url     : https://prove2.me/submissions/cf134d05-dff1-48b5-afad-59ae18f09e6e

-- Generated from ChapterSoftmaxJacobian.lean — solution of BookProof.ChapterSoftmaxJacobian.deriv_scoreSoftmax_score
import Mathlib
import Definitions.hex_84.hex_39.Def_ChapterSoftmaxJacobian
import Theorems.hex_ab.hex_30.Thm_BookProof_ChapterSoftmaxJacobian_hasDerivAt_scoreSoftmax_score
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxJacobian



open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m : ℕ}

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (beta : ℝ) (s : Fin m → ℝ) (i j : Fin m) :
    deriv (fun t : ℝ => scoreSoftmax beta (scorePerturb s i t) j) 0
      = softmaxJacobian beta s i j := (hasDerivAt_scoreSoftmax_score beta s i j).deriv
