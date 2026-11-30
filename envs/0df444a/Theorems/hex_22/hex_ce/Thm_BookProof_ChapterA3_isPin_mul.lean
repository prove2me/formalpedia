-- Prove2me | Theorems.hex_22.hex_ce.Thm_BookProof_ChapterA3_isPin_mul
-- name    : BookProof.ChapterA3.isPin_mul
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-06T12:32:15.75988+00:00
-- url     : https://prove2.me/theorems/22cefb04-450d-424c-873b-860f3c44073e
-- title:
--   `BookProof.ChapterA3.isPin_mul` {S₁ S₂ : Matrix (Fin 4) (Fin 4) ℝ} (h1 : IsPin S₁) (h2 : IsPin S₂) : IsPin (S₁ * S₂)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterA3c`.
--
--   `BookProof.ChapterA3.isPin_mul` {S₁ S₂ : Matrix (Fin 4) (Fin 4) ℝ} (h1 : IsPin S₁) (h2 : IsPin S₂) : IsPin (S₁ * S₂)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterA3.isPin_mul`.

-- Generated from ChapterA3c.lean — theorem BookProof.ChapterA3.isPin_mul
import Mathlib
import Definitions.hex_83.hex_c9.Def_ChapterA3c
import Definitions.hex_be.hex_a5.Def_ChapterA3
open BookProof.ChapterA3


open Matrix
open scoped ComplexConjugate

theorem BookProof.ChapterA3.isPin_mul {S₁ S₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (h1 : IsPin S₁) (h2 : IsPin S₂) : IsPin (S₁ * S₂) := by sorry
