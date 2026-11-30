-- Prove2me | Theorems.hex_04.hex_1c.Thm_BookProof_ChapterAttentionOutput_headOutput_const
-- name    : BookProof.ChapterAttentionOutput.headOutput_const
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T18:33:35.804209+00:00
-- url     : https://prove2.me/theorems/041cdca8-4b83-4820-a231-07565cb2ab3a
-- title:
--   `BookProof.ChapterAttentionOutput.headOutput_const` (beta : ℝ) (s : Fin m → ℝ) (w : E) (i : Fin m) : headOutput beta s (fun _ => w) = w
-- statement:
--   Prove the following Lean 4 theorem from `ChapterAttentionOutput`.
--
--   `BookProof.ChapterAttentionOutput.headOutput_const` (beta : ℝ) (s : Fin m → ℝ) (w : E) (i : Fin m) : headOutput beta s (fun _ => w) = w
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterAttentionOutput.headOutput_const`.

-- Generated from ChapterAttentionOutput.lean — theorem BookProof.ChapterAttentionOutput.headOutput_const
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Mathlib
import Definitions.hex_63.hex_08.Def_ChapterAttentionOutput
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterAttentionOutput


open scoped BigOperators

open Filter Topology

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem BookProof.ChapterAttentionOutput.headOutput_const (beta : ℝ) (s : Fin m → ℝ) (w : E) (i : Fin m) :
    headOutput beta s (fun _ => w) = w := by sorry
