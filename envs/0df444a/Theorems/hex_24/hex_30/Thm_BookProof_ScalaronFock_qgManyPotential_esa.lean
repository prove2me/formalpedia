-- Prove2me | Theorems.hex_24.hex_30.Thm_BookProof_ScalaronFock_qgManyPotential_esa
-- name    : BookProof.ScalaronFock.qgManyPotential_esa
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:24:35.040075+00:00
-- url     : https://prove2.me/theorems/243096ab-8ffc-4d3f-bba5-9d9f17ce5a54
-- title:
--   `BookProof.ScalaronFock.qgManyPotential_esa` (M alpha : ℝ) (n : ℕ) : EssentiallySelfAdjointOn (ccDomain (qgSector n)) (opCc (qgManyPotential M alpha n) (contDiff_qgManyPotential M
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronFockEsa`.
--
--   `BookProof.ScalaronFock.qgManyPotential_esa` (M alpha : ℝ) (n : ℕ) : EssentiallySelfAdjointOn (ccDomain (qgSector n)) (opCc (qgManyPotential M alpha n) (contDiff_qgManyPotential M alpha n))
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronFock.qgManyPotential_esa`.

-- Generated from ChapterScalaronFockEsa.lean — theorem BookProof.ScalaronFock.qgManyPotential_esa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_1f.hex_4c.Def_ChapterScalaronFockEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
open BookProof.ScalaronEsa
open BookProof.ScalaronFock


open Filter Topology MeasureTheory SchwartzMap


open BookProof.FarisLavine BookProof.Starobinsky BookProof.ScalaronEsa
open BookProof.DirectSumEsa BookProof.StoneBridge BookProof.EsaClosure
open BookProof.QuantumGravityDensitized BookProof.ChapterStoneResolvent

noncomputable section

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]

theorem BookProof.ScalaronFock.qgManyPotential_esa (M alpha : ℝ) (n : ℕ) :
    EssentiallySelfAdjointOn (ccDomain (qgSector n))
      (opCc (qgManyPotential M alpha n) (contDiff_qgManyPotential M alpha n)) := by sorry
