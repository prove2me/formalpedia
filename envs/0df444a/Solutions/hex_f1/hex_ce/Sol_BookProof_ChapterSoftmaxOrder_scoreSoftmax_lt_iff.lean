-- Prove2me | solution 1 for BookProof.ChapterSoftmaxOrder.scoreSoftmax_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:43:32.834569+00:00
-- url     : https://prove2.me/submissions/71bbc95d-20bc-421d-a88e-a05e3fdfbe6d

-- Generated from ChapterSoftmaxOrder.lean — solution of BookProof.ChapterSoftmaxOrder.scoreSoftmax_lt_iff
import Mathlib
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Theorems.hex_f8.hex_7e.Thm_BookProof_ChapterSoftmaxOrder_scoreSoftmax_le_iff
import Definitions.hex_63.hex_fc.Def_ChapterSoftmaxBorn
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxOrder



open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxBorn BookProof.ChapterSoftmaxSharpness

variable {m : ℕ}

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {beta : ℝ} (hbeta : 0 < beta) (s : Fin m → ℝ) (i j : Fin m) :
    scoreSoftmax beta s i < scoreSoftmax beta s j ↔ s i < s j := by

  rw [← not_le, ← not_le, scoreSoftmax_le_iff hbeta]
