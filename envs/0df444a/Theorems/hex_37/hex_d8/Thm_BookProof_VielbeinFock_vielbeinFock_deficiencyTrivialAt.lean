-- Prove2me | Theorems.hex_37.hex_d8.Thm_BookProof_VielbeinFock_vielbeinFock_deficiencyTrivialAt
-- name    : BookProof.VielbeinFock.vielbeinFock_deficiencyTrivialAt
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T16:51:49.615614+00:00
-- url     : https://prove2.me/theorems/37d8eefb-ff35-4199-a835-9c198c5085b0
-- title:
--   `BookProof.VielbeinFock.vielbeinFock_deficiencyTrivialAt` (M alpha : ℝ) (d : ℕ) (om : Fin d → ℝ) {z : ℂ} (hz : z.im ≠ 0) : DeficiencyTrivialAt (vielbeinFockCore d) (vielbeinFockHam
-- statement:
--   Prove the following Lean 4 theorem from `ChapterVielbeinFiberFock`.
--
--   `BookProof.VielbeinFock.vielbeinFock_deficiencyTrivialAt` (M alpha : ℝ) (d : ℕ) (om : Fin d → ℝ) {z : ℂ} (hz : z.im ≠ 0) : DeficiencyTrivialAt (vielbeinFockCore d) (vielbeinFockHamiltonian M alpha d om) z
--
--   Formalization note: Lean 4 identifier `BookProof.VielbeinFock.vielbeinFock_deficiencyTrivialAt`.

-- Generated from ChapterVielbeinFiberFock.lean — theorem BookProof.VielbeinFock.vielbeinFock_deficiencyTrivialAt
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
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.VielbeinFock


open Filter Topology MeasureTheory


open BookProof.Starobinsky BookProof.ScalaronEsa BookProof.ScalaronFock
open BookProof.DirectSumEsa BookProof.StoneBridge BookProof.EsaClosure
open BookProof.FarisLavine BookProof.ChapterStoneResolvent

noncomputable section

theorem BookProof.VielbeinFock.vielbeinFock_deficiencyTrivialAt (M alpha : ℝ) (d : ℕ) (om : Fin d → ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    DeficiencyTrivialAt (vielbeinFockCore d) (vielbeinFockHamiltonian M alpha d om) z := by sorry
