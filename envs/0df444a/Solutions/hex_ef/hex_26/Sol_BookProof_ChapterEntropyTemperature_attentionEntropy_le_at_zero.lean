-- Prove2me | solution 1 for BookProof.ChapterEntropyTemperature.attentionEntropy_le_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T06:40:59.00159+00:00
-- url     : https://prove2.me/submissions/d8269f5b-621d-47e0-b356-2678c6fa8448

-- Generated from ChapterEntropyTemperature.lean — solution of BookProof.ChapterEntropyTemperature.attentionEntropy_le_at_zero
import Mathlib
import Definitions.hex_97.hex_db.Def_ChapterEntropyTemperature
import Theorems.hex_4f.hex_00.Thm_BookProof_ChapterEntropyTemperature_attentionEntropy_antitoneOn
open BookProof.ChapterEntropyTemperature



open scoped BigOperators

noncomputable section


open BookProof.ChapterAttentionEntropy BookProof.ChapterSoftmaxSharpness

variable {m : ℕ}

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (s : Fin m → ℝ) (i : Fin m) {beta : ℝ}
    (hbeta : 0 ≤ beta) : attentionEntropy beta s ≤ attentionEntropy 0 s := attentionEntropy_antitoneOn s i (Set.self_mem_Ici) (Set.mem_Ici.2 hbeta) hbeta
