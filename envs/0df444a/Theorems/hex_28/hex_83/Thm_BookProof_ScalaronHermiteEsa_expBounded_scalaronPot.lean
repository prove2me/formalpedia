-- Prove2me | Theorems.hex_28.hex_83.Thm_BookProof_ScalaronHermiteEsa_expBounded_scalaronPot
-- name    : BookProof.ScalaronHermiteEsa.expBounded_scalaronPot
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:42:49.987579+00:00
-- url     : https://prove2.me/theorems/28838e27-d218-4a49-bcd8-cd6290791d7a
-- title:
--   `BookProof.ScalaronHermiteEsa.expBounded_scalaronPot` (M alpha : ℝ) (hM : 0 < M) : ExpBounded (scalaronPot M alpha)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronHermiteEsa`.
--
--   `BookProof.ScalaronHermiteEsa.expBounded_scalaronPot` (M alpha : ℝ) (hM : 0 < M) : ExpBounded (scalaronPot M alpha)
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronHermiteEsa.expBounded_scalaronPot`.

-- Generated from ChapterScalaronHermiteEsa.lean — theorem BookProof.ScalaronHermiteEsa.expBounded_scalaronPot
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_f6.hex_77.Def_ChapterScalaronHermiteEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
open BookProof.HermiteProductCore
open BookProof.QgHermiteCore
open BookProof.Starobinsky
open BookProof.ScalaronHermiteEsa



open MeasureTheory Complex MvPolynomial FourierTransform
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine BookProof.Starobinsky
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.ScalaronHermiteEsa.expBounded_scalaronPot (M alpha : ℝ) (hM : 0 < M) : ExpBounded (scalaronPot M alpha) := by sorry
