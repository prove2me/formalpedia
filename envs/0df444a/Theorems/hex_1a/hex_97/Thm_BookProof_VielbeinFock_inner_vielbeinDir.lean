-- Prove2me | Theorems.hex_1a.hex_97.Thm_BookProof_VielbeinFock_inner_vielbeinDir
-- name    : BookProof.VielbeinFock.inner_vielbeinDir
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T16:49:43.38188+00:00
-- url     : https://prove2.me/theorems/1a97a285-f2d9-4b14-93e0-4765f94f4c4c
-- title:
--   `BookProof.VielbeinFock.inner_vielbeinDir` (d n : ℕ) (x : vielbeinSector d n) (j : Fin n) (i : Fin (d + 1)) : (inner ℝ x (vielbeinDir d n j i) : ℝ) = x (j, i)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterVielbeinFiberFock`.
--
--   `BookProof.VielbeinFock.inner_vielbeinDir` (d n : ℕ) (x : vielbeinSector d n) (j : Fin n) (i : Fin (d + 1)) : (inner ℝ x (vielbeinDir d n j i) : ℝ) = x (j, i)
--
--   Formalization note: Lean 4 identifier `BookProof.VielbeinFock.inner_vielbeinDir`.

-- Generated from ChapterVielbeinFiberFock.lean — theorem BookProof.VielbeinFock.inner_vielbeinDir
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_1f.hex_4c.Def_ChapterScalaronFockEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_2e.hex_f8.Def_ChapterVielbeinFiberFock
open BookProof.VielbeinFock


open Filter Topology MeasureTheory


open BookProof.Starobinsky BookProof.ScalaronEsa BookProof.ScalaronFock
open BookProof.DirectSumEsa BookProof.StoneBridge BookProof.EsaClosure
open BookProof.FarisLavine BookProof.ChapterStoneResolvent

noncomputable section

theorem BookProof.VielbeinFock.inner_vielbeinDir (d n : ℕ) (x : vielbeinSector d n) (j : Fin n) (i : Fin (d + 1)) :
    (inner ℝ x (vielbeinDir d n j i) : ℝ) = x (j, i) := by sorry
