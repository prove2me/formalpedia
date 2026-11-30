-- Prove2me | Theorems.hex_12.hex_c6.Thm_BookProof_ChapterEntropyTemperature_hasDerivAt_attentionEntropy
-- name    : BookProof.ChapterEntropyTemperature.hasDerivAt_attentionEntropy
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-08T02:49:54.49999+00:00
-- url     : https://prove2.me/theorems/12c6ad32-ec81-4062-9831-f7f9ba3bcf63
-- title:
--   `BookProof.ChapterEntropyTemperature.hasDerivAt_attentionEntropy` (beta : ℝ) (s : Fin m → ℝ) (i : Fin m) : HasDerivAt (fun b : ℝ => attentionEntropy b s) (-(beta * varScore beta s)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterEntropyTemperature`.
--
--   `BookProof.ChapterEntropyTemperature.hasDerivAt_attentionEntropy` (beta : ℝ) (s : Fin m → ℝ) (i : Fin m) : HasDerivAt (fun b : ℝ => attentionEntropy b s) (-(beta * varScore beta s)) beta
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterEntropyTemperature.hasDerivAt_attentionEntropy`.

-- Generated from ChapterEntropyTemperature.lean — theorem BookProof.ChapterEntropyTemperature.hasDerivAt_attentionEntropy
import Definitions.hex_be.hex_ce.Def_ChapterAttentionEntropy
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Mathlib
import Definitions.hex_97.hex_db.Def_ChapterEntropyTemperature
import Definitions.hex_ff.hex_7c.Def_ChapterSoftmaxFluctuation
open BookProof.ChapterEntropyTemperature


open scoped BigOperators

noncomputable section


open BookProof.ChapterAttentionEntropy BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxFluctuation

variable {m : ℕ}

theorem BookProof.ChapterEntropyTemperature.hasDerivAt_attentionEntropy (beta : ℝ) (s : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun b : ℝ => attentionEntropy b s) (-(beta * varScore beta s)) beta := by sorry
