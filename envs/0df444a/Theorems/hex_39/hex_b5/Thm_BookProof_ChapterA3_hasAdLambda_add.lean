-- Prove2me | Theorems.hex_39.hex_b5.Thm_BookProof_ChapterA3_hasAdLambda_add
-- name    : BookProof.ChapterA3.hasAdLambda_add
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T17:45:41.80279+00:00
-- url     : https://prove2.me/theorems/39b5b203-e991-42a1-896c-f38f54502397
-- title:
--   `BookProof.ChapterA3.hasAdLambda_add` {G₁ G₂ A₁ A₂ : Matrix (Fin 4) (Fin 4) ℝ} (h1 : HasAdLambda G₁ A₁) (h2 : HasAdLambda G₂ A₂) : HasAdLambda (G₁ + G₂) (A₁ + A₂)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterA3e`.
--
--   `BookProof.ChapterA3.hasAdLambda_add` {G₁ G₂ A₁ A₂ : Matrix (Fin 4) (Fin 4) ℝ} (h1 : HasAdLambda G₁ A₁) (h2 : HasAdLambda G₂ A₂) : HasAdLambda (G₁ + G₂) (A₁ + A₂)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterA3.hasAdLambda_add`.

-- Generated from ChapterA3e.lean — theorem BookProof.ChapterA3.hasAdLambda_add
import Mathlib
import Definitions.hex_39.hex_8a.Def_ChapterA3e
import Definitions.hex_83.hex_c9.Def_ChapterA3c
import Definitions.hex_be.hex_a5.Def_ChapterA3
open BookProof.ChapterA3


open Matrix

theorem BookProof.ChapterA3.hasAdLambda_add {G₁ G₂ A₁ A₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (h1 : HasAdLambda G₁ A₁) (h2 : HasAdLambda G₂ A₂) :
    HasAdLambda (G₁ + G₂) (A₁ + A₂) := by sorry
