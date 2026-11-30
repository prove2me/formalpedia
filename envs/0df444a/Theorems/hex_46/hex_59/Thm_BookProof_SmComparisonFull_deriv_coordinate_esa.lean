-- Prove2me | Theorems.hex_46.hex_59.Thm_BookProof_SmComparisonFull_deriv_coordinate_esa
-- name    : BookProof.SmComparisonFull.deriv_coordinate_esa
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T22:59:45.490137+00:00
-- url     : https://prove2.me/theorems/465931bc-0a2e-4030-a077-d8d540c0b20d
-- title:
--   `BookProof.SmComparisonFull.deriv_coordinate_esa` : EssentiallySelfAdjointOn (ccDomain ℝ) (opCc (fun x : ℝ => x ^ 2) contDiff_pow2)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmComparisonFull`.
--
--   `BookProof.SmComparisonFull.deriv_coordinate_esa` : EssentiallySelfAdjointOn (ccDomain ℝ) (opCc (fun x : ℝ => x ^ 2) contDiff_pow2)
--
--   Formalization note: Lean 4 identifier `BookProof.SmComparisonFull.deriv_coordinate_esa`.

-- Generated from ChapterSmComparisonFull.lean — theorem BookProof.SmComparisonFull.deriv_coordinate_esa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_24.hex_ea.Def_ChapterTensorSumChain
import Definitions.hex_67.hex_8c.Def_ChapterSmComparison
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Mathlib
import Definitions.hex_6a.hex_76.Def_ChapterSmComparisonFull
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
open BookProof.ScalaronEsa



open BookProof.FarisLavine
open BookProof.ScalaronEsa
open BookProof.StoneBridge BookProof.ChapterStoneResolvent BookProof.EsaClosure
open MeasureTheory
open BookProof.SmComparison

noncomputable section

theorem BookProof.SmComparisonFull.deriv_coordinate_esa :
    EssentiallySelfAdjointOn (ccDomain ℝ) (opCc (fun x : ℝ => x ^ 2) contDiff_pow2) := by sorry
