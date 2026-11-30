-- Prove2me | Theorems.hex_3b.hex_fc.Thm_BookProof_ChapterFreeFieldBornSectionBij_bornMap_injOn_nonneg
-- name    : BookProof.ChapterFreeFieldBornSectionBij.bornMap_injOn_nonneg
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T06:57:25.060478+00:00
-- url     : https://prove2.me/theorems/3bfc8f03-a54f-4259-a7a6-174bb08df77d
-- title:
--   `BookProof.ChapterFreeFieldBornSectionBij.bornMap_injOn_nonneg` : Set.InjOn (bornMap : EuclideanSpace ℝ (Fin n) → _) (nonnegOrthant n)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornSectionBij`.
--
--   `BookProof.ChapterFreeFieldBornSectionBij.bornMap_injOn_nonneg` : Set.InjOn (bornMap : EuclideanSpace ℝ (Fin n) → _) (nonnegOrthant n)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornSectionBij.bornMap_injOn_nonneg`.

-- Generated from ChapterFreeFieldBornSectionBij.lean — theorem BookProof.ChapterFreeFieldBornSectionBij.bornMap_injOn_nonneg
import Definitions.hex_01.hex_12.Def_ChapterFreeFieldGaussian
import Definitions.hex_47.hex_a0.Def_ChapterFreeFieldSphere
import Definitions.hex_b4.hex_4e.Def_ChapterFreeFieldSphereSupport
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Definitions.hex_0f.hex_4e.Def_ChapterFreeFieldBornSurj
import Mathlib
import Definitions.hex_58.hex_e2.Def_ChapterFreeFieldBornSectionBij
open BookProof.ChapterFreeFieldBornSectionBij

variable {n : ℕ}


open MeasureTheory
open BookProof.ChapterFreeFieldGaussian BookProof.ChapterFreeFieldSphere
open BookProof.ChapterFreeFieldSphereSupport BookProof.ChapterFreeFieldBorn
open BookProof.ChapterFreeFieldBornSurj

theorem BookProof.ChapterFreeFieldBornSectionBij.bornMap_injOn_nonneg :
    Set.InjOn (bornMap : EuclideanSpace ℝ (Fin n) → _) (nonnegOrthant n) := by sorry
