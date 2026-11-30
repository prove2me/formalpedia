-- Prove2me | Theorems.hex_45.hex_c7.Thm_BookProof_ScalaronFock_qgScalaronModeFock_symmetric
-- name    : BookProof.ScalaronFock.qgScalaronModeFock_symmetric
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T17:09:32.206339+00:00
-- url     : https://prove2.me/theorems/45c7b601-7766-4873-96c6-ccf83bf12491
-- title:
--   `BookProof.ScalaronFock.qgScalaronModeFock_symmetric` : SymmetricOn (modeFockCore a b M alpha Rc phi) (qgScalaronModeFockHamiltonian a b M alpha Rc phi)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronFockEsa`.
--
--   `BookProof.ScalaronFock.qgScalaronModeFock_symmetric` : SymmetricOn (modeFockCore a b M alpha Rc phi) (qgScalaronModeFockHamiltonian a b M alpha Rc phi)
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronFock.qgScalaronModeFock_symmetric`.

-- Generated from ChapterScalaronFockEsa.lean — theorem BookProof.ScalaronFock.qgScalaronModeFock_symmetric
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_1f.hex_4c.Def_ChapterScalaronFockEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
open BookProof.FarisLavine
open BookProof.ScalaronEsa
open BookProof.ScalaronFock


open Filter Topology MeasureTheory SchwartzMap


open BookProof.FarisLavine BookProof.Starobinsky BookProof.ScalaronEsa
open BookProof.DirectSumEsa BookProof.StoneBridge BookProof.EsaClosure
open BookProof.QuantumGravityDensitized BookProof.ChapterStoneResolvent

noncomputable section

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
variable (a b : ℕ → ℕ → ℝ) (M alpha : ℝ) (Rc phi : ℕ → ℕ → ℝ)

theorem BookProof.ScalaronFock.qgScalaronModeFock_symmetric :
    SymmetricOn (modeFockCore a b M alpha Rc phi)
      (qgScalaronModeFockHamiltonian a b M alpha Rc phi) := by sorry
