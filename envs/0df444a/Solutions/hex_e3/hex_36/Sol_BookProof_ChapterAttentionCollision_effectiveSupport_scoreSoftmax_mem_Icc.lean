-- Prove2me | solution 1 for BookProof.ChapterAttentionCollision.effectiveSupport_scoreSoftmax_mem_Icc
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T22:44:59.752803+00:00
-- url     : https://prove2.me/submissions/c274bf39-21b9-4951-82d1-06141fecac73

-- Generated from ChapterAttentionCollision.lean — solution of BookProof.ChapterAttentionCollision.effectiveSupport_scoreSoftmax_mem_Icc
import Mathlib
import Definitions.hex_5d.hex_d1.Def_ChapterAttentionCollision
import Theorems.hex_19.hex_11.Thm_BookProof_ChapterAttentionCollision_one_le_effectiveSupport
import Theorems.hex_5f.hex_b6.Thm_BookProof_ChapterAttentionCollision_effectiveSupport_le_card
import Theorems.hex_4e.hex_7f.Thm_BookProof_ChapterSoftmaxOrder_scoreSoftmax_le_one
import Theorems.hex_2c.hex_07.Thm_BookProof_ChapterSoftmaxOrder_scoreSoftmax_nonneg
import Theorems.hex_fb.hex_1b.Thm_BookProof_ChapterSoftmaxOrder_scoreSoftmax_sum_one
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterAttentionCollision



open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m : ℕ}

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (beta : ℝ) (s : Fin m → ℝ) (i : Fin m) :
    effectiveSupport (scoreSoftmax beta s) ∈ Set.Icc (1 : ℝ) (m : ℝ) :=
  ⟨one_le_effectiveSupport (scoreSoftmax_nonneg beta s) (scoreSoftmax_le_one beta s)
        (scoreSoftmax_sum_one beta s i),
      effectiveSupport_le_card (scoreSoftmax_sum_one beta s i)⟩
