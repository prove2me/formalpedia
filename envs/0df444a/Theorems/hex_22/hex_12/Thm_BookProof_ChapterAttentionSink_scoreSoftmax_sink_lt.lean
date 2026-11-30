-- Prove2me | Theorems.hex_22.hex_12.Thm_BookProof_ChapterAttentionSink_scoreSoftmax_sink_lt
-- name    : BookProof.ChapterAttentionSink.scoreSoftmax_sink_lt
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T18:45:34.942989+00:00
-- url     : https://prove2.me/theorems/221260b7-4ebe-4d65-883d-eaca21d177cc
-- title:
--   `BookProof.ChapterAttentionSink.scoreSoftmax_sink_lt` (beta s0 : ℝ) (s : Fin m → ℝ) (j : Fin m) : scoreSoftmax beta (Fin.cons s0 s) j.succ < scoreSoftmax beta s j
-- statement:
--   Prove the following Lean 4 theorem from `ChapterAttentionSink`.
--
--   `BookProof.ChapterAttentionSink.scoreSoftmax_sink_lt` (beta s0 : ℝ) (s : Fin m → ℝ) (j : Fin m) : scoreSoftmax beta (Fin.cons s0 s) j.succ < scoreSoftmax beta s j
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterAttentionSink.scoreSoftmax_sink_lt`.

-- Generated from ChapterAttentionSink.lean — theorem BookProof.ChapterAttentionSink.scoreSoftmax_sink_lt
import Definitions.hex_72.hex_c8.Def_ChapterObservableExpectation
import Mathlib
import Definitions.hex_0c.hex_c4.Def_ChapterAttentionSink
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterAttentionSink


open scoped BigOperators

noncomputable section


open BookProof.ChapterObservableExpectation BookProof.ChapterSoftmaxSharpness

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem BookProof.ChapterAttentionSink.scoreSoftmax_sink_lt (beta s0 : ℝ) (s : Fin m → ℝ) (j : Fin m) :
    scoreSoftmax beta (Fin.cons s0 s) j.succ < scoreSoftmax beta s j := by sorry
