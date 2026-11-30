-- Prove2me | Theorems.hex_33.hex_46.Thm_BookProof_ChapterGravitySplit_spatialPart_add_timePart
-- name    : BookProof.ChapterGravitySplit.spatialPart_add_timePart
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T11:50:50.385982+00:00
-- url     : https://prove2.me/theorems/33468c00-4d05-4014-9fd5-b9e4e3a31f3b
-- title:
--   `BookProof.ChapterGravitySplit.spatialPart_add_timePart` (v x : Fin 4 → ℝ) : spatialPart v x + timePart v x = x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterGravitySplit`.
--
--   `BookProof.ChapterGravitySplit.spatialPart_add_timePart` (v x : Fin 4 → ℝ) : spatialPart v x + timePart v x = x
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterGravitySplit.spatialPart_add_timePart`.

-- Generated from ChapterGravitySplit.lean — theorem BookProof.ChapterGravitySplit.spatialPart_add_timePart
import Mathlib
import Definitions.hex_fc.hex_45.Def_ChapterGravitySplit
import Definitions.hex_2d.hex_94.Def_ChapterGravityProjector
import Definitions.hex_8c.hex_c4.Def_ChapterGravityTimeProj
open BookProof.ChapterGravityProjector
open BookProof.ChapterGravityTimeProj
open BookProof.ChapterGravitySplit



open Matrix
open scoped BigOperators
open BookProof.ChapterGravityProjector
open BookProof.ChapterGravityTimeProj

theorem BookProof.ChapterGravitySplit.spatialPart_add_timePart (v x : Fin 4 → ℝ) :
    spatialPart v x + timePart v x = x := by sorry
