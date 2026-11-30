-- Prove2me | Theorems.hex_32.hex_6b.Thm_BookProof_SmBrstGhost_embedMatter_smul
-- name    : BookProof.SmBrstGhost.embedMatter_smul
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T13:25:42.690384+00:00
-- url     : https://prove2.me/theorems/326b7396-1023-45df-8fe3-cb045449675f
-- title:
--   `BookProof.SmBrstGhost.embedMatter_smul` (m : ℕ) (c : ℂ) (M : Matrix (Fin m) (Fin m) ℂ) : embedMatter m (c • M) = c • embedMatter m M
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmBrstGhost`.
--
--   `BookProof.SmBrstGhost.embedMatter_smul` (m : ℕ) (c : ℂ) (M : Matrix (Fin m) (Fin m) ℂ) : embedMatter m (c • M) = c • embedMatter m M
--
--   Formalization note: Lean 4 identifier `BookProof.SmBrstGhost.embedMatter_smul`.

-- Generated from ChapterSmBrstGhost.lean — theorem BookProof.SmBrstGhost.embedMatter_smul
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_9e.hex_15.Def_ChapterYangMillsSU3
import Mathlib
import Definitions.hex_a0.hex_bb.Def_ChapterSmBrstGhost
open BookProof.SmBrstGhost



open BookProof.SmCar BookProof.BRSTNilpotent BookProof.YangMillsSU3

noncomputable section

variable {m : ℕ}
variable {R : Type*} [Ring R] [Algebra ℝ R] {n : ℕ}
variable {N : ℕ}

theorem BookProof.SmBrstGhost.embedMatter_smul (m : ℕ) (c : ℂ) (M : Matrix (Fin m) (Fin m) ℂ) :
    embedMatter m (c • M) = c • embedMatter m M := by sorry
