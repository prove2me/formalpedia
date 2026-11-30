-- Prove2me | Theorems.hex_22.hex_79.Thm_BookProof_ScalaronFock_qgFockCore_dense
-- name    : BookProof.ScalaronFock.qgFockCore_dense
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:24:38.000556+00:00
-- url     : https://prove2.me/theorems/22794e46-8999-470e-9c57-dc864643bbbf
-- title:
--   `BookProof.ScalaronFock.qgFockCore_dense` : Dense ((qgFockCore : Submodule ℂ qgFock) : Set qgFock)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronFockEsa`.
--
--   `BookProof.ScalaronFock.qgFockCore_dense` : Dense ((qgFockCore : Submodule ℂ qgFock) : Set qgFock)
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronFock.qgFockCore_dense`.

-- Generated from ChapterScalaronFockEsa.lean — theorem BookProof.ScalaronFock.qgFockCore_dense
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_1f.hex_4c.Def_ChapterScalaronFockEsa
open BookProof.ScalaronFock


open Filter Topology MeasureTheory SchwartzMap


open BookProof.FarisLavine BookProof.Starobinsky BookProof.ScalaronEsa
open BookProof.DirectSumEsa BookProof.StoneBridge BookProof.EsaClosure
open BookProof.QuantumGravityDensitized BookProof.ChapterStoneResolvent

noncomputable section

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]

theorem BookProof.ScalaronFock.qgFockCore_dense : Dense ((qgFockCore : Submodule ℂ qgFock) : Set qgFock) := by sorry
