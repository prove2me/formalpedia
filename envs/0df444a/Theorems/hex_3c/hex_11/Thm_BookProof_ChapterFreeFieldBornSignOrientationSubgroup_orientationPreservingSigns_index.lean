-- Prove2me | Theorems.hex_3c.hex_11.Thm_BookProof_ChapterFreeFieldBornSignOrientationSubgroup_orientationPreservingSigns_index
-- name    : BookProof.ChapterFreeFieldBornSignOrientationSubgroup.orientationPreservingSigns_index
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-06T03:59:34.748695+00:00
-- url     : https://prove2.me/theorems/3c119869-1c4d-410a-84f8-1410808f5433
-- title:
--   `BookProof.ChapterFreeFieldBornSignOrientationSubgroup.orientationPreservingSigns_index` (n : ℕ) : (orientationPreservingSigns (n + 1)).index = 2
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornSignOrientationSubgroup`.
--
--   `BookProof.ChapterFreeFieldBornSignOrientationSubgroup.orientationPreservingSigns_index` (n : ℕ) : (orientationPreservingSigns (n + 1)).index = 2
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornSignOrientationSubgroup.orientationPreservingSigns_index`.

-- Generated from ChapterFreeFieldBornSignOrientationSubgroup.lean — theorem BookProof.ChapterFreeFieldBornSignOrientationSubgroup.orientationPreservingSigns_index
import Definitions.hex_d2.hex_39.Def_ChapterFreeFieldBornSignHom
import Definitions.hex_5b.hex_b3.Def_ChapterFreeFieldBornSignMatrix
import Definitions.hex_19.hex_3d.Def_ChapterFreeFieldBornSignOrientation
import Definitions.hex_14.hex_4f.Def_ChapterFreeFieldBornSignOrientationKernel
import Definitions.hex_e5.hex_ee.Def_ChapterFreeFieldBornSignOrientationCard
import Mathlib
import Definitions.hex_24.hex_45.Def_ChapterFreeFieldBornSignOrientationSubgroup
open BookProof.ChapterFreeFieldBornSignOrientationSubgroup

variable {n : ℕ}


open BookProof.ChapterFreeFieldBornSignHom
open BookProof.ChapterFreeFieldBornSignMatrix
open BookProof.ChapterFreeFieldBornSignOrientation
open BookProof.ChapterFreeFieldBornSignOrientationKernel
open BookProof.ChapterFreeFieldBornSignOrientationCard

theorem BookProof.ChapterFreeFieldBornSignOrientationSubgroup.orientationPreservingSigns_index (n : ℕ) :
    (orientationPreservingSigns (n + 1)).index = 2 := by sorry
